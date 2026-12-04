-- Prove2me | Theorems.hex_71.hex_1e.Thm_P2M_GlobalTheory_ExpImage_Sum_act___4a76fad4a0cf
-- name    : P2M_GlobalTheory_ExpImage_Sum_act___4a76fad4a0cf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:40.221921+00:00
-- url     : https://prove2.me/theorems/711eac43-e7e1-51dd-985e-5c50cb3f0118
-- title:
--   P2 M Global Theory Exp Image Sum act   4a76fad4a0cf: P2 M Global Theory Exp Image Sum act   4a76fad4a0cf
-- statement:
--   The P2 M Global Theory Exp Image Sum act   4a76fad4a0cf construction uses the P2 M Global Theory Exp Image Sum act   4a76fad4a0cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeRhamElementOfCocycleRecursion.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeRhamElementOfCocycleRecursion.lean#L30-L36

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_37.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTowerStatement
import Definitions.hex_9f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAddFilClosedInDeRhamPeriodRingStatement
import Definitions.hex_db.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowMulInvPowMemAinfFilLatticeStatement
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfCocycleRecursionOfFrobeniusTwistStatement
import Definitions.hex_9d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesLimitLatStatement
import Definitions.hex_3f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvIoPiStatement
import Definitions.hex_41.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamElementOfCocycleRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
noncomputable section
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.Sum
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_ExpImage_Sum_act___4a76fad4a0cf {K : FinExt l} {h : GQ l} (hh : h ∈ Hinf K) : AI.actW h AI.μ = AI.μ := by sorry

alias «GlobalTheory».«ExpImage».«Sum».«act_μ» := P2M_GlobalTheory_ExpImage_Sum_act___4a76fad4a0cf
