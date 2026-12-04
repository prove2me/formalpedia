-- Prove2me | Theorems.hex_81.hex_c1.Thm_GlobalTheory_ExpImage_Values_norm_int_mul
-- name    : GlobalTheory.ExpImage.Values.norm_int_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:14.388101+00:00
-- url     : https://prove2.me/theorems/81c17a55-9f1c-5051-bdc5-3f61443831a2
-- title:
--   Values: norm int mul
-- statement:
--   The Values construction uses the norm int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicFrobeniusTwistedValueEq.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicFrobeniusTwistedValueEq.lean#L72-L76

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_c2.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrKIsometricAndOneSubSurjectiveStatement
import Definitions.hex_9d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntWeightsCompatibleRootsOfUnityLevelsStatement
import Definitions.hex_ff.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicFrobeniusTwistedValueEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.Values
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l)

theorem GlobalTheory.ExpImage.Values.norm_int_mul {z : ℤ} {x : ↥(K0 K)} (hx : ‖(x : Om l)‖ ≤ 1) :
    ‖(((z : ↥(K0 K)) * x : ↥(K0 K)) : Om l)‖ ≤ 1 := by sorry
