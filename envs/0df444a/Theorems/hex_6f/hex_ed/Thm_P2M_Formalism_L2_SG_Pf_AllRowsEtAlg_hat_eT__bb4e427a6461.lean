-- Prove2me | Theorems.hex_6f.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_AllRowsEtAlg_hat_eT__bb4e427a6461
-- name    : P2M_Formalism_L2_SG_Pf_AllRowsEtAlg_hat_eT__bb4e427a6461
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:05:31.266715+00:00
-- url     : https://prove2.me/theorems/6fed1351-14a7-5f49-972d-f0da8e2a3400
-- title:
--   P2 M Formalism L2 SG Pf All Rows Et Alg hat e T  bb4e427a6461: P2 M Formalism L2 SG Pf All Rows Et Alg hat e T  bb4e427a6461
-- statement:
--   The P2 M Formalism L2 SG Pf All Rows Et Alg hat e T  bb4e427a6461 construction uses the P2 M Formalism L2 SG Pf All Rows Et Alg hat e T  bb4e427a6461 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsEtAlg.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsEtAlg.lean#L41-L43

import Mathlib
import Definitions.hex_fe.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsES
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtAlg
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} {X : HidaSetting D} (hS : Function.Surjective (rhoX X))
include hS

theorem P2M_Formalism_L2_SG_Pf_AllRowsEtAlg_hat_eT__bb4e427a6461 (S : Set (Tup2 D)) (γ : G0g D.nd) : hat hS (eT X S) γ = (Ehat hS * ES S).coeff γ := by sorry

alias «Formalism».«L2».«SG».«Pf».«AllRowsEtAlg».«hat_eT'» := P2M_Formalism_L2_SG_Pf_AllRowsEtAlg_hat_eT__bb4e427a6461
