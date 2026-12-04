-- Prove2me | Theorems.hex_87.hex_08.Thm_P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_cT_smul__c5e7d2b79627
-- name    : P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_cT_smul__c5e7d2b79627
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:25:29.98173+00:00
-- url     : https://prove2.me/theorems/87085c34-0b79-5361-9b7f-026d7b7b4196
-- title:
--   P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf Levi Elt Pf c T smul  c5e7d2b79627: P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf Levi Elt Pf c T smul  c5e7d2b79627
-- statement:
--   The P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf Levi Elt Pf c T smul  c5e7d2b79627 construction uses the P2 M Formalism L2 SG Pf Norm Steps Levi Onto SPf Levi Elt Pf c T smul  c5e7d2b79627 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L51-L53

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable (I : AutInst) {k : ℕ}

theorem P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_cT_smul__c5e7d2b79627 {m p : Type} (a : I.E ⊗[I.F] Af I.F) (M : Matrix m p (I.E ⊗[I.F] Af I.F)) :
    Formalism.UG.cT (sigA I) (a • M) = sigA I a • Formalism.UG.cT (sigA I) M := by sorry

alias «Formalism».«L2».«SG».«Pf».«NormSteps».«LeviOntoSPf».«LeviEltPf».«cT_smul'» := P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_cT_smul__c5e7d2b79627
