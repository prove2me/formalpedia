-- Prove2me | Theorems.hex_cb.hex_b8.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_smooth_vLet
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.smooth_vLet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:11.180125+00:00
-- url     : https://prove2.me/theorems/cbb82ab6-5b99-588f-8a91-73a0296826f7
-- title:
--   Single Entry Hermitian Products: smooth v Let
-- statement:
--   The Single Entry Hermitian Products construction uses the smooth v Let property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocOfSmoothOnH.lean#L138-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocOfSmoothOnH.lean#L138-L152

import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.PBG
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.smooth_vLet (z z' : Fin (2 * r + k + 1) → ℂ) (i : ℕ) (hi : i ≤ r) (l : C.Letter) (e : Fin 2)
    {Dm : Set (Mat k r)} (hDm : IsOpen Dm) {Φ : Mat k r → E} (hΦ : Q.SmoothLev k r 0 Dm Φ)
    (hne : ∀ g ∈ Dm, Dmin k r z z' g ⟨i, by omega⟩ ≠ 0) :
    Q.SmoothLev k r 0 Dm (D.vLet k r z z' i hi l e Φ) := by sorry
