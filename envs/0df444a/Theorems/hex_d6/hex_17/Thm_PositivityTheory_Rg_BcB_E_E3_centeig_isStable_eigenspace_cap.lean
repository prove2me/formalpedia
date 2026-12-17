-- Prove2me | Theorems.hex_d6.hex_17.Thm_PositivityTheory_Rg_BcB_E_E3_centeig_isStable_eigenspace_cap
-- name    : PositivityTheory.Rg.BcB.E.E3.centeig.isStable_eigenspace_cap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:54.076528+00:00
-- url     : https://prove2.me/theorems/d617352c-3ec3-5988-a2cd-2354c528ac75
-- title:
--   centeig: is Stable eigenspace cap
-- statement:
--   The centeig construction uses the is Stable eigenspace cap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/CentralEigenvalues/IsStableEigenspaceCap.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/CentralEigenvalues/IsStableEigenspaceCap.lean#L15-L19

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
open PositivityTheory.Rg.BcB.E.E3.centeig

theorem PositivityTheory.Rg.BcB.E.E3.centeig.isStable_eigenspace_cap {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ} (τ : E →+* ℂ)
    (u c : ℂ) : IsStable (Module.End.eigenspace (cap (a := N) τ u) c) := by sorry
