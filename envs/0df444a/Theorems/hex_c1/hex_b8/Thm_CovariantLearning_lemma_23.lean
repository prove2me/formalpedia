-- Prove2me | Theorems.hex_c1.hex_b8.Thm_CovariantLearning_lemma_23
-- name    : CovariantLearning.lemma_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:26.978399+00:00
-- url     : https://prove2.me/theorems/c1b81a2f-adb1-5746-8e96-d38ecec4b152
-- title:
--   Lemma 23 — binning to directions: Prob[‖û − u‖₂ > h√(2q)/√s₀] ≤ E + s₀ under a coupling
-- statement:
--   **Lemma 23** (from bins to directions), arXiv:2609.39280v1, p. 50. In the construction of Lemma 22, for every input on `Sym^t(ℂ^q)` and every `0 < s₀ ≤ 1` with `h√(2q) < 2√s₀`, the ideal Hayashi outcome `u` and the protocol output `û` (step 3) admit a coupling with `Prob[‖û - u‖₂ > h√(2q)/√s₀] ≤ E + s₀`, `E = ε_B + 2q(δ + h√(2t+1))`.
--
--   Differences from the source:
--   - reading: the construction of Sec. 6.2 (B̃ of Prop. 20, the QHT implementation Ṽ, the phase P, binning with ⊥) → explicit hypotheses: B̃ an isometry with ‖(B̃ − B_{t,2q}V_+^{⊗t})P_sym‖_op ≤ ε_B, Ṽ an isometry satisfying Eq. (328) with accuracy δ + h√(2t+1), N ≥ t+1 levels, M = 2^e ≥ 2; reason: declared in BRIEF.json; these are exactly the properties the proofs use
--   - encoding: the ideal Hayashi outcome u and the protocol output û admit a coupling → a probability measure on pairs whose marginals are the law of û and the Hayashi law; reason: definition of a coupling
--   - generalization: QHT error budget η < δ < 1/2 (p. 49) with Eq. (328) → every δ ≥ 0 for which Eq. (328) holds; reason: the proof uses only Eq. (328); specializes to the paper's δ
--   - reading: the Hayashi measurement of Sec. 2.4, set up for "an unknown pure state |ψ⟩ ∈ ℂ^q for q ≥ 2" (the result itself states no range for t, q) → q ≥ 2 and every t ≥ 0; reason: Sec. 2.4 (p. 9) defines the Hayashi measurement used here in the setting q ≥ 2; no restriction on t is stated or added
-- source:
--   arXiv:2609.39280v1, Lemma 23, p. 50

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_d5.hex_ee.Def_CovariantLearning_HayashiImpl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 23** (from bins to directions), arXiv:2609.39280v1, p. 50. In the construction of
Lemma 22, for every input on `Sym^t(ℂ^q)` and every `0 < s₀ ≤ 1` with `h√(2q) < 2√s₀`, the ideal
Hayashi outcome `u` and the protocol output `û` (step 3) admit a coupling with
`Prob[‖û - u‖₂ > h√(2q)/√s₀] ≤ E + s₀`, `E = ε_B + 2q(δ + h√(2t+1))`. -/
theorem lemma_23 (t q : ℕ) (hq : 2 ≤ q) (N M : ℕ) (hN : t + 1 ≤ N)
    (hM : ∃ e : ℕ, 1 ≤ e ∧ M = 2 ^ e) {Wk Wv : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Wv]
    [DecidableEq Wv] (w₀ : Wk) (v₀ : Wv) (Bt : Matrix (OccRegs q N × Wk) (Fin t → Fin q) ℂ)
    (Vt : Matrix (Fin M × Wv) (Fin N) ℂ) (εB δ : ℝ) (hεB : 0 ≤ εB) (hδ : 0 ≤ δ)
    (hBt : IsIsometry Bt) (hBerr : opNorm ((Bt - step1Ideal t q N w₀) * symProj t q) ≤ εB)
    (hVt : IsIsometry Vt)
    (hQHT : QHTAccurate t N M Vt v₀ (δ + gridH M * Real.sqrt (2 * t + 1))) (s₀ : ℝ) (hs₀ : 0 < s₀) (hs₀1 : s₀ ≤ 1)
    (hh : gridH M * Real.sqrt (2 * q) < 2 * Real.sqrt s₀)
    (ρ : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) (hρ : IsDensity ρ)
    (hsym : SupportedOn (symSubspace t (Fin q)) ρ) :
    ∃ π : MeasureTheory.Measure ((Fin q → ℂ) × (Fin q → ℂ)),
      π.map Prod.fst = implDirLaw t q N M Bt Vt ρ ∧ π.map Prod.snd = hayashiLaw t ρ ∧
      π {p | gridH M * Real.sqrt (2 * q) / Real.sqrt s₀ < vnorm (p.1 - p.2)} ≤
        ENNReal.ofReal (εB + 2 * q * (δ + gridH M * Real.sqrt (2 * t + 1)) + s₀) := by sorry

end CovariantLearning
