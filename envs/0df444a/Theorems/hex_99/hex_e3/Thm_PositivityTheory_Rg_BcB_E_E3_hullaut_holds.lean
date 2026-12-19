-- Prove2me | Theorems.hex_99.hex_e3.Thm_PositivityTheory_Rg_BcB_E_E3_hullaut_holds
-- name    : PositivityTheory.Rg.BcB.E.E3.hullaut_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:20:46.625586+00:00
-- url     : https://prove2.me/theorems/99e37538-8a64-55c4-9319-e65591e0d2cd
-- title:
--   E3: hullaut holds
-- statement:
--   The E3 construction uses the hullaut holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/CentralEigenvalues/IsStableEigenspaceCap.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/CentralEigenvalues/IsStableEigenspaceCap.lean#L28-L36

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_dc.hex_65.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_CentralEigenvalues_IsStableEigenspaceCap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3

theorem PositivityTheory.Rg.BcB.E.E3.hullaut_holds : HullAut := by sorry
