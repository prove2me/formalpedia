-- Prove2me | Theorems.hex_a0.hex_5e.Thm_PI_UnitaryGroupMassFormula_CntFormula_gmap_mem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.gmap_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:35:46.278663+00:00
-- url     : https://prove2.me/theorems/a05e3d0d-2ab7-4204-b5f8-3bfde310380f
-- title:
--   Cnt Formula: gmap mem
-- statement:
--   The Cnt Formula construction uses the gmap mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/TransMemUnipotentIntegral.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/TransMemUnipotentIntegral.lean#L45-L49

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.gmap_mem {D : Formalism.BasicNotions.D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (h : Formalism.HermitianLatticesTheory.gmap n Λ = Λ) {y : (VS D).V} (hy : y ∈ Λ) :
    n y ∈ Λ := by sorry
