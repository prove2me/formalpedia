-- Prove2me | Theorems.hex_a5.hex_ed.Thm_GlobalTheory_SeeSaw_placeLaws_finiteIntegrals
-- name    : GlobalTheory.SeeSaw.placeLaws_finiteIntegrals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:37:34.926344+00:00
-- url     : https://prove2.me/theorems/a5edc2f4-48d9-5559-b1c3-1f29694204d6
-- title:
--   See Saw: place Laws finite Integrals
-- statement:
--   The See Saw construction uses the place Laws finite Integrals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawPlaceLawsGiveFiniteIntegralLaws.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawPlaceLawsGiveFiniteIntegralLaws.lean#L21-L29

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepEqTwoThetaColumnLiftsStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftPeriodRankZeroFubiniCompactQuotient
import Definitions.hex_9f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentityStatement
import Definitions.hex_24.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutesStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocallyFiniteOfTupleConditionsStatement
import Definitions.hex_dc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValueStatement
import Definitions.hex_72.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFiniteIntegralsDoubleStepValueStatement
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawPlaceLawsGiveFiniteIntegralLaws
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw

theorem GlobalTheory.SeeSaw.placeLaws_finiteIntegrals : ∀ (D : D7) (c : Comm D) (v : VCom c) (𝒯 : Type) (t : 𝒯 → Tup c)
    (w : ∀ s, VTup (t s)), c.Is → c.VolLast → v.Is → (∀ s, (t s).Is) → (∀ s, PlaceLaws v (w s)) →
    (∀ s, (t s).LocFin) ∧ ValX t ∧ ValLastX t := by sorry
