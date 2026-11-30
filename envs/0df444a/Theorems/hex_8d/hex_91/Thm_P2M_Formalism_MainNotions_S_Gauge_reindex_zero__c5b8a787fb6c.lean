-- Prove2me | Theorems.hex_8d.hex_91.Thm_P2M_Formalism_MainNotions_S_Gauge_reindex_zero__c5b8a787fb6c
-- name    : P2M_Formalism_MainNotions_S_Gauge_reindex_zero__c5b8a787fb6c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:10:43.163208+00:00
-- url     : https://prove2.me/theorems/8d91f940-d33a-479c-8060-babcc981b85d
-- title:
--   P2 M Formalism Main Notions S Gauge reindex zero  c5b8a787fb6c: P2 M Formalism Main Notions S Gauge reindex zero  c5b8a787fb6c
-- statement:
--   The P2 M Formalism Main Notions S Gauge reindex zero  c5b8a787fb6c construction uses the P2 M Formalism Main Notions S Gauge reindex zero  c5b8a787fb6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L21-L23

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Definitions.hex_fd.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem P2M_Formalism_MainNotions_S_Gauge_reindex_zero__c5b8a787fb6c (e : α ≃ β) : reindex e e (0 : Matrix α α ℂ) = 0 := by sorry

alias «Formalism».«MainNotions».«S».«Gauge».«reindex_zero'» := P2M_Formalism_MainNotions_S_Gauge_reindex_zero__c5b8a787fb6c
