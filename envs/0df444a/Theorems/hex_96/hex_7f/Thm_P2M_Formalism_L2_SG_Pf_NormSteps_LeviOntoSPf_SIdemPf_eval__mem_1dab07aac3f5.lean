-- Prove2me | Theorems.hex_96.hex_7f.Thm_P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_SIdemPf_eval__mem_1dab07aac3f5
-- name    : P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_SIdemPf_eval__mem_1dab07aac3f5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:25:34.854587+00:00
-- url     : https://prove2.me/theorems/967fdb31-1baf-5688-bf2c-14ec19ef0af0
-- title:
--   P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf SIdem Pf eval  mem 1dab07aac3f5: P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf SIdem Pf eval  mem 1dab07aac3f5
-- statement:
--   The P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf SIdem Pf eval  mem 1dab07aac3f5 construction uses the P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf SIdem Pf eval  mem 1dab07aac3f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsSIdem.lean#L185-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsSIdem.lean#L185-L188

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsSIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Polynomial Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.SIdemPf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_SIdemPf_eval__mem_1dab07aac3f5 (r : Polynomial ↥(Formalism.UG.intAd X.B.I.F)) {u : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F}
    (hu : u ∈ IntAf X.B.I.F X.B.I.E) : r.eval₂ (phi X) u ∈ IntAf X.B.I.F X.B.I.E := by sorry

alias «Formalism».«L2».«SG».«Pf».«NormSteps».«LeviOntoSPf».«SIdemPf».«eval₂_mem» := P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_SIdemPf_eval__mem_1dab07aac3f5
