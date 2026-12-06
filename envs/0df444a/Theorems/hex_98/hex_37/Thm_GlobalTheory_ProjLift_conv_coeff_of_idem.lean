-- Prove2me | Theorems.hex_98.hex_37.Thm_GlobalTheory_ProjLift_conv_coeff_of_idem
-- name    : GlobalTheory.ProjLift.conv_coeff_of_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:56.974614+00:00
-- url     : https://prove2.me/theorems/9837b810-1e91-547b-9658-5b07eb8ecd99
-- title:
--   Proj Lift: conv coeff of idem
-- statement:
--   The Proj Lift construction uses the conv coeff of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodProjectorLevelMultiplicitySpaceMemGoodRows.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodProjectorLevelMultiplicitySpaceMemGoodRows.lean#L71-L74

import Mathlib
import Definitions.hex_b3.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ProjectiveLiftExistence
import Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelMultiplicityStableUnderActionStatement
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_7b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasTypeOfMemMult
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvIdempotentAct
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ProjLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ProjLift.conv_coeff_of_idem {H : Type} [Group H] [Fintype H] {e : MonoidAlgebra ℂ H} (he : e * e = e) (g : H) :
    ∑ a, e.coeff a * e.coeff (a⁻¹ * g) = e.coeff g := by sorry
