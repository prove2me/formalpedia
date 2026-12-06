-- Prove2me | Theorems.hex_a7.hex_67.Thm_GlobalTheory_DerCont_commute_isRealLine_finPts
-- name    : GlobalTheory.DerCont.commute_isRealLine_finPts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:48:27.109487+00:00
-- url     : https://prove2.me/theorems/a7679f9f-2b4b-5ac8-a583-a3f5a9c0a003
-- title:
--   Der Cont: commute is Real Line fin Pts
-- statement:
--   The Der Cont construction uses the commute is Real Line fin Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedRealLineDerivUnitaryAdelic.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedRealLineDerivUnitaryAdelic.lean#L15-L19

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_3d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondKindCoordinatesInfiniteAdelicUnitaryPointsStatement
import Definitions.hex_7f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedRealLineDerivUnitaryAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut Filter Topology
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DerCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.DerCont.commute_isRealLine_finPts {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) (t : ℝ) {k : GAd σ J}
    (hk : k ∈ finPts σ J) : Commute (γ t) k := by sorry
