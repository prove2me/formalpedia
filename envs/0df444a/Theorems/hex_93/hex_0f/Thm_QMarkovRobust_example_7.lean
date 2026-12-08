-- Prove2me | Theorems.hex_93.hex_0f.Thm_QMarkovRobust_example_7
-- name    : QMarkovRobust.example_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:09.447424+00:00
-- url     : https://prove2.me/theorems/930f61e2-f3bb-5eb5-9e65-1be9ea805fe6
-- title:
--   Example 7 — $I(A:C|B)_{\zeta(d)}=1+\log\frac d{d+1}<1$ while $\Delta(\zeta(d))\ge\log d$
-- statement:
--   Let $d\ge1$. Let $\zeta(d)$ be a pure state on $A\otimes B\otimes C$ with $\dim A=\dim C=d$ and $\dim B=d(d+1)/2$ that purifies the completely mixed state on the symmetric subspace of $AC$, that is, $\zeta_{AC}=\operatorname{Tr}_B\zeta=\Pi_+/(d(d+1)/2)$. Then
--   $$I(A:C|B)_{\zeta(d)}=1+\log\frac d{d+1}<1,\qquad S(\zeta_A)=\log d,\qquad\Delta(\zeta(d))\ge\log d$$
--   (bits).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: infimum over Markov states µ on all finite-dimensional extensions Â ⊇ A, B̂ ⊇ B, Ĉ ⊇ C, ρ carried along the embeddings (Eq. (25), p. 5) → Delta ρ = ⨅ over a b c : ℕ, isometries V_A : A → ℂ^a, V_B : B → ℂ^b, V_C : C → ℂ^c and Markov µ on Fin a × Fin b × Fin c of relEnt ((V_A ⊗ V_B ⊗ V_C) ρ (V_A ⊗ V_B ⊗ V_C)†) µ, in EReal; reason: every finite-dimensional extension with its isometric embedding is unitarily equivalent to some ℂ^n with an isometry, and D is unitarily invariant; dimensions are unbounded as in the paper
--   - encoding: a pure state ψ_ABC → a unit vector ψ (star ψ ⬝ᵥ ψ = 1) and its density matrix pureState ψ = |ψ⟩⟨ψ|; Δ(ψ) means Delta (pureState ψ); reason: standard identification of pure states with unit vectors
--   - reading: '|ζ(d)⟩ is the purification of the completely mixed state on the symmetric subspace', B of dimension d(d+1)/2 → every unit vector ζ on Fin d × Fin (d(d+1)/2) × Fin d with margAC (pureState ζ) = (2/(d(d+1))) • Π_+; reason: all such purifications differ by a unitary on B; the statement holds for each
--   - reading: d unrestricted → 1 ≤ d; reason: d = 0 has no state; d = 1 is the degenerate case I = 0 < 1, Δ ≥ 0
--   - encoding: A and C of dimension d, the symmetric subspace of AC → A = C = Fin d and Π_+ = (1 + F)/2 for the swap in the common basis; reason: the paper's symmetric subspace presupposes this identification
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Example 7, p. 12

import Mathlib
import Definitions.hex_2d.hex_9e.Def_QMarkovRobust_Delta
import Definitions.hex_4c.hex_f7.Def_QMarkovRobust_Symmetric

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Example 7 (PDF p. 12), Eqs. (75)-(76).
For every `d ≥ 1` and every pure state `ζ(d)` on `A ⊗ B ⊗ C` with `dim A = dim C = d`,
`dim B = d(d+1)/2`, that purifies the completely mixed state on the symmetric subspace of `AC`
(`ζ_AC = Π_+ / (d(d+1)/2)`): `I(A:C|B)_ζ = 1 + log(d/(d+1)) < 1`, `S(A) = log d` and
`Δ(ζ) ≥ log d` (bits). -/
theorem example_7 (d : ℕ) (hd : 1 ≤ d) (ζ : Fin d × Fin (d * (d + 1) / 2) × Fin d → ℂ)
    (hζ : IsUnitVec ζ)
    (hAC : margAC (pureState ζ) = ((2 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) • symProj d) :
    cmi (pureState ζ) = 1 + Real.logb 2 ((d : ℝ) / ((d : ℝ) + 1)) ∧
      1 + Real.logb 2 ((d : ℝ) / ((d : ℝ) + 1)) < 1 ∧
      vnEntropy (margA (pureState ζ)) = Real.logb 2 d ∧
      ((Real.logb 2 d : ℝ) : EReal) ≤ Delta (pureState ζ) := by sorry

end QMarkovRobust
