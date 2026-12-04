-- Prove2me | Theorems.hex_c4.hex_f0.Thm_P2M_Formalism_L2_SG_Pf_scalarFrameCT_explicit__d7e9c4795008
-- name    : P2M_Formalism_L2_SG_Pf_scalarFrameCT_explicit__d7e9c4795008
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:10:12.953341+00:00
-- url     : https://prove2.me/theorems/c4f0a63c-eac8-5e29-bb1e-e3e37533fd4c
-- title:
--   P2 M Formalism L2 SG Pf scalar Frame CT explicit  d7e9c4795008: P2 M Formalism L2 SG Pf scalar Frame CT explicit  d7e9c4795008
-- statement:
--   The P2 M Formalism L2 SG Pf scalar Frame CT explicit  d7e9c4795008 construction uses the P2 M Formalism L2 SG Pf scalar Frame CT explicit  d7e9c4795008 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameIota.lean#L264-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameIota.lean#L264-L265

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameIotaA
import Definitions.hex_83.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfM
import Definitions.hex_79.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameIota
import Theorems.hex_62.hex_60.Thm_Formalism_L2_SG_Pf_scalarFrameCT_explicit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.Pf.ScalarFramePf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_scalarFrameCT_explicit__d7e9c4795008 : type_of% (scalarFrameCT_explicit iotaStep_holds) := by sorry

alias «Formalism».«L2».«SG».«Pf».«scalarFrameCT_explicit'» := P2M_Formalism_L2_SG_Pf_scalarFrameCT_explicit__d7e9c4795008
