-- Prove2me | Theorems.hex_c4.hex_af.Thm_CovariantLearning_lemma_22
-- name    : CovariantLearning.lemma_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:27.041076+00:00
-- url     : https://prove2.me/theorems/c4afc7f1-a72b-5f08-b386-223e1e0c8091
-- title:
--   Lemma 22 — steps 1–2 of the qubit protocol are within ε_B + 2q(δ + h√(2t+1)) of binned heterodyne detection (half diamond norm)
-- statement:
--   **Lemma 22** (error before normalization), arXiv:2609.39280v1, p. 49. In the construction of Sec. 6.2 (an isometric step-1 implementation `B̃` with `‖B̃ - B_{t,2q}V_+^{⊗t}‖_{op,Sym^t} ≤ ε_B`, an isometric QHT implementation `Ṽ` per register satisfying Eq. (328) with accuracy `δ + h√(2t+1)`), the measurement `M̃` of steps 1-2 and the binned heterodyne measurement `M_het,bin` (overflow merged into `⊥`), as quantum-to-classical channels on inputs supported on `Sym^t(ℂ^q)`, satisfy `½‖M̃ - M_het,bin‖_⋄ ≤ ε_B + 2q(δ + h√(2t+1)) =: E`.
--
--   Differences from the source:
--   - reading: the construction of Sec. 6.2 (B̃ of Prop. 20, the QHT implementation Ṽ, the phase P, binning with ⊥) → explicit hypotheses: B̃ an isometry with ‖(B̃ − B_{t,2q}V_+^{⊗t})P_sym‖_op ≤ ε_B, Ṽ an isometry satisfying Eq. (328) with accuracy δ + h√(2t+1), N ≥ t+1 levels, M = 2^e ≥ 2; reason: declared in BRIEF.json; these are exactly the properties the proofs use
--   - encoding: ½‖M̃ − M_het,bin‖_⋄ for measurements → both measurements as quantum-to-classical maps onto the alphabet G_M^{2q} ∪ {⊥}, precomposed with the projector onto Sym^t (inputs on Sym^t with reference); reason: standard rendering of a diamond distance between measurements
--   - generalization: QHT error budget η < δ < 1/2 (p. 49) with Eq. (328) → every δ ≥ 0 for which Eq. (328) holds; reason: the proof uses only Eq. (328); specializes to the paper's δ
--   - reading: the Hayashi measurement of Sec. 2.4, set up for "an unknown pure state |ψ⟩ ∈ ℂ^q for q ≥ 2" (the result itself states no range for t, q) → q ≥ 2 and every t ≥ 0; reason: Sec. 2.4 (p. 9) defines the Hayashi measurement used here in the setting q ≥ 2; no restriction on t is stated or added
-- source:
--   arXiv:2609.39280v1, Lemma 22, p. 49

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_d5.hex_ee.Def_CovariantLearning_HayashiImpl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 22** (error before normalization), arXiv:2609.39280v1, p. 49. In the construction of
Sec. 6.2 (an isometric step-1 implementation `B̃` with `‖B̃ - B_{t,2q}V_+^{⊗t}‖_{op,Sym^t} ≤ ε_B`,
an isometric QHT implementation `Ṽ` per register satisfying Eq. (328) with accuracy
`δ + h√(2t+1)`), the measurement `M̃` of steps 1-2 and the binned heterodyne measurement
`M_het,bin` (overflow merged into `⊥`), as quantum-to-classical channels on inputs supported on
`Sym^t(ℂ^q)`, satisfy `½‖M̃ - M_het,bin‖_⋄ ≤ ε_B + 2q(δ + h√(2t+1)) =: E`. -/
theorem lemma_22 (t q : ℕ) (hq : 2 ≤ q) (N M : ℕ) (hN : t + 1 ≤ N)
    (hM : ∃ e : ℕ, 1 ≤ e ∧ M = 2 ^ e) {Wk Wv : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Wv]
    [DecidableEq Wv] (w₀ : Wk) (v₀ : Wv) (Bt : Matrix (OccRegs q N × Wk) (Fin t → Fin q) ℂ)
    (Vt : Matrix (Fin M × Wv) (Fin N) ℂ) (εB δ : ℝ) (hεB : 0 ≤ εB) (hδ : 0 ≤ δ)
    (hBt : IsIsometry Bt) (hBerr : opNorm ((Bt - step1Ideal t q N w₀) * symProj t q) ≤ εB)
    (hVt : IsIsometry Vt)
    (hQHT : QHTAccurate t N M Vt v₀ (δ + gridH M * Real.sqrt (2 * t + 1))) :
    dDiamondFun (fun X => implQC t q N M Bt Vt (symProj t q * X * symProj t q))
        (fun X => hetBinQC t q M (symProj t q * X * symProj t q)) ≤
      εB + 2 * q * (δ + gridH M * Real.sqrt (2 * t + 1)) := by sorry

end CovariantLearning
