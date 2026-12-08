-- Prove2me | Theorems.hex_aa.hex_ae.Thm_GlobalTheory_BiActRight_resS_symm_swap
-- name    : GlobalTheory.BiActRight.resS_symm_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T07:01:40.225131+00:00
-- url     : https://prove2.me/theorems/aaaef38b-696f-50ce-bd3f-14f1c0abbdfe
-- title:
--   Bi Act Right: res S symm swap
-- statement:
--   The Bi Act Right construction uses the res S symm swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsJointlySmoothBiThetaWeilRepSecondVariable.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsJointlySmoothBiThetaWeilRepSecondVariable.lean#L37-L39

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorCommutesSuperpositionSlicesSourceStatement
import Definitions.hex_28.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilConjugationAdjointRuleStandardCharStatement
import Definitions.hex_a6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaWeilRepSecondVariable
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5b.hex_23.Thm_GlobalTheory_WeilSlice_resS_symm_swap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BiActRight
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ChiGrid GlobalTheory.BiTransfer
variable {D : D7}

theorem GlobalTheory.BiActRight.resS_symm_swap {W A B : HSp D} (d : OrthDec W A B) (T : HSp D) (u : WO A T) (y : WO B T) :
    (d.symm.resS T).symm (y, u) = (d.resS T).symm (u, y) := by sorry
