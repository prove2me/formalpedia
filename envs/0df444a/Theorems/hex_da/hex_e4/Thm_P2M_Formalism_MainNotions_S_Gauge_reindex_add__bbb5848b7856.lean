-- Prove2me | Theorems.hex_da.hex_e4.Thm_P2M_Formalism_MainNotions_S_Gauge_reindex_add__bbb5848b7856
-- name    : P2M_Formalism_MainNotions_S_Gauge_reindex_add__bbb5848b7856
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:44.60027+00:00
-- url     : https://prove2.me/theorems/dae4d4b0-0370-51f2-b3c9-db79c25329dc
-- title:
--   P2 M Formalism Main Notions S Gauge reindex add  bbb5848b7856: P2 M Formalism Main Notions S Gauge reindex add  bbb5848b7856
-- statement:
--   The P2 M Formalism Main Notions S Gauge reindex add  bbb5848b7856 construction uses the P2 M Formalism Main Notions S Gauge reindex add  bbb5848b7856 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L17-L19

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

theorem P2M_Formalism_MainNotions_S_Gauge_reindex_add__bbb5848b7856 (e : α ≃ β) (A B : Matrix α α ℂ) : reindex e e (A + B) = reindex e e A + reindex e e B := by sorry

alias «Formalism».«MainNotions».«S».«Gauge».«reindex_add'» := P2M_Formalism_MainNotions_S_Gauge_reindex_add__bbb5848b7856
