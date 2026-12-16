-- Prove2me | Theorems.hex_a9.hex_99.Thm_GlobalTheory_ThLoc_inputs_of_algT
-- name    : GlobalTheory.ThLoc.inputs_of_algT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:10:44.373186+00:00
-- url     : https://prove2.me/theorems/a999e486-e858-59ad-93f8-579432e28e27
-- title:
--   Th Loc: inputs of alg T
-- statement:
--   The Th Loc construction uses the inputs of alg T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalisedThetaCMCurveTheoremsOfAlgebraicTransla.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalisedThetaCMCurveTheoremsOfAlgebraicTransla.lean#L18-L26

import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_c2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JInvNormLeOne
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodOrdinaryModelAtTwoCmLatticeSevenModEight
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocJetsAll
import Definitions.hex_b2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntSExpMulTranslate
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceExtendsToIso
import Definitions.hex_90.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaCMCurveTheoremsOfAlgebraicTransla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.ThLoc

theorem GlobalTheory.ThLoc.inputs_of_algT (hT : Formalism.L2.KerInert.AlgTAll) : Inputs := by sorry
