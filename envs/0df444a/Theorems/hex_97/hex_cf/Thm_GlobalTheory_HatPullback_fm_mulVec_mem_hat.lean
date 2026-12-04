-- Prove2me | Theorems.hex_97.hex_cf.Thm_GlobalTheory_HatPullback_fm_mulVec_mem_hat
-- name    : GlobalTheory.HatPullback.fm_mulVec_mem_hat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:12:26.758959+00:00
-- url     : https://prove2.me/theorems/97cf66b2-9dda-5cc0-963a-5d8f4d264e8c
-- title:
--   Hat Pullback: fm mul Vec mem hat
-- statement:
--   The Hat Pullback construction uses the fm mul Vec mem hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicCompletionComapRationalMatrix.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicCompletionComapRationalMatrix.lean#L37-L47

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnitaryMoveSelfDualToSplit
import Definitions.hex_fa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCColumnLatticeOfOrthonormalFrame
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCompletionComapRationalMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HatPullback
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.HatPullback.fm_mulVec_mem_hat (M : Matrix (Fin n) (Fin n) E) {L L' : Set (Fin n → E)}
    (h : ∀ x ∈ L, M *ᵥ x ∈ L') {w : Fin n → GlobalTheory.AdLat.RA F E} (hw : w ∈ GlobalTheory.AdLat.hat F L) :
    GlobalTheory.UnRep.fm F M *ᵥ w ∈ GlobalTheory.AdLat.hat F L' := by sorry
