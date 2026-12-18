-- Prove2me | Theorems.hex_a3.hex_da.Thm_KidneyCore_lemma_4
-- name    : KidneyCore.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:17.791134+00:00
-- url     : https://prove2.me/theorems/a3dad83b-f0be-5535-bf62-b7b8f81292b3
-- title:
--   Lemma 4 — logarithmic independent odd-cycle count
-- statement:
--   Uniformly over assignments to $g$ groups with least positive arc probability $p$, the expected maximum independent odd-cycle count is at most $C\log(|V|+2)$, and it exceeds the same bound with probability at most $(|V|+2)^{-3}$.
--
--   Differences from the source:
--   - generalization: $E[\nu(G)]=O(\log |V|)$ and $\nu(G)=O(\log |V|)$ with probability tending to one → one uniform $C(g,p)$, the equivalent $\log(|V|+2)$ convention, and the explicit $(|V|+2)^{-3}$ tail established in Appendix B.2; reason: the proof gives this stronger finite-size tail and hence the printed asymptotic claim.
-- source:
--   arXiv:2602.10725v2, Lemma 4

import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

namespace KidneyCore

open MeasureTheory

/-- Lemma 4, arXiv:2602.10725v2, pp. 14–15 and Appendix B.2: uniformly over group assignments,
the independent odd-cycle number is logarithmic in expectation and with an explicit probability
tending to one. -/
theorem lemma_4 :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω) (ν : Ω → ℕ),
          M.HasParameters g p 2 →
          (∀ ω, IsIndependentOddCycleNumber (M.economyAt ω).graph (ν ω)) →
          Integrable (fun ω => (ν ω : ℝ)) M.μ →
          (∫ ω, (ν ω : ℝ) ∂M.μ) ≤ logarithmicBound C (Nat.card V) ∧
          M.μ {ω | (ν ω : ℝ) ≤ logarithmicBound C (Nat.card V)} ≥
            1 - thirdPowerTail (Nat.card V) := by sorry

end KidneyCore
