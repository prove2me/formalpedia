-- Prove2me | Theorems.hex_8e.hex_e3.Thm_MultiQHT_proposition_A_2
-- name    : MultiQHT.proposition_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:52.165029+00:00
-- url     : https://prove2.me/theorems/8ee34d7e-98ec-59a1-8ec1-14f2390f4d36
-- title:
--   Proposition A.2 — measured Rényi O’Donnell–Venkateswaran inequality $L_\alpha(\mathrm{Loss})\le\mathrm{Succ}^\alpha Q^{\mathbb M}_\alpha(\rho_m\|\rho)+\mathrm{Fail}^\alpha\mathrm{Loss}^{1-\alpha}$
-- statement:
--   Let $\rho$ be a density operator and $\Pi_1,\dots,\Pi_m$ orthogonal projections on a separable Hilbert space, with $K_0$, Succ, Fail, Loss and $\rho_m$ as in (160)–(162). Then for every $0<\alpha<1$:
--
--   (170) $L_\alpha(\mathrm{Loss})\le\mathrm{Succ}^\alpha Q^{\mathbb M}_\alpha(\rho_m\|\rho)+\mathrm{Fail}^\alpha\mathrm{Loss}^{1-\alpha}$.
--
--   (171) If $\mathrm{Succ}>0$, then $L_\alpha(\mathrm{Loss})\le(1-\mathrm{Fail})^\alpha e^{(\alpha-1)D^{\mathbb M}_\alpha(\rho_m\|\rho)}+\mathrm{Fail}^\alpha\mathrm{Loss}^{1-\alpha}$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: Succ^α Q^M_α(ρ_m‖ρ) in (170), with ρ_m = K_0ρK_0†/Succ defined only for Succ > 0 → ρ_m := Succ⁻¹ K_0ρK_0† (Lean Succ⁻¹ = 0 at Succ = 0), so the term is 0^α · Q^M_α(0‖ρ) = 0 at Succ = 0; reason: equals Q^M_α(K_0ρK_0†‖ρ) by homogeneity, which is 0 when Succ = 0 (then K_0ρK_0† = 0); keeps every case of (170)
--   - encoding: Q^M_α (168): infimum over all POVMs {M_z} → infimum over POVMs with finitely many outcomes; reason: truncations of a countable POVM converge to its value, so the infimum is the same
--   - encoding: D^M_α = (α−1)⁻¹ log Q^M_α and e^{(α−1)D^M_α} in (171) → measuredD in EReal (+∞ when Q^M_α = 0) and EReal.exp((α−1)·D^M_α) read in ℝ; reason: e^{(α−1)·(+∞)} = 0 = Q^M_α; same values
-- source:
--   arXiv:2606.06246v1, Proposition A.2, p. 21

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_db.hex_3b.Def_MultiQHT_UnionBound

open QAlgorithms.Papers.Independent.Next46.P02

/-!
Proposition A.2 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 21: the measured Rényi
O'Donnell–Venkateswaran inequality, in the setting (160)–(162) of Appendix A: a density operator
`ρ` and orthogonal projections `Π_1, …, Π_m` on a separable Hilbert space,
`Succ = Tr[K_0 ρ K_0†]`, `Fail = 1 − Succ`, `Loss = Σ_t Tr[ρ Π̄_t]`, `ρ_m = K_0 ρ K_0† / Succ`.

Encoding of `Succ = 0` in (170): `ρ_m = Succ⁻¹ K_0 ρ K_0†` is `0` in Lean, so
`Succ^α Q^M_α(ρ_m‖ρ) = 0^α · Q^M_α(0‖ρ) = 0`, which equals `Q^M_α(K_0 ρ K_0†‖ρ) = 0` (the paper's
homogeneous reading `Succ^α Q^M_α(ρ_m‖ρ) = Q^M_α(K_0ρK_0†‖ρ)`). (171) keeps `Succ > 0`.
-/

namespace MultiQHT

/-- Proposition A.2: for every `0 < α < 1`, (170)
`L_α(Loss) ≤ Succ^α Q^M_α(ρ_m‖ρ) + Fail^α Loss^{1−α}`, and, for `Succ > 0`, (171)
`L_α(Loss) ≤ (1 − Fail)^α e^{(α−1) D^M_α(ρ_m‖ρ)} + Fail^α Loss^{1−α}`. -/
theorem proposition_A_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ)
    {m : ℕ} (proj : Fin m → H →L[ℂ] H) (hproj : ∀ t, IsStarProjection (proj t))
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    LFun α (lossSum ρ proj) ≤
        succProb ρ proj ^ α * measuredQ α (postState ρ proj) ρ +
          failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α) ∧
      (0 < succProb ρ proj →
        LFun α (lossSum ρ proj) ≤
          (1 - failProb ρ proj) ^ α *
              (EReal.exp (((α - 1 : ℝ) : EReal) * measuredD α (postState ρ proj) ρ)).toReal +
            failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α)) := by sorry

end MultiQHT
