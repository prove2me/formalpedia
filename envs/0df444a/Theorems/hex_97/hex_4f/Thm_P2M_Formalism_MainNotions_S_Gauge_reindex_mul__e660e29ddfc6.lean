-- Prove2me | Theorems.hex_97.hex_4f.Thm_P2M_Formalism_MainNotions_S_Gauge_reindex_mul__e660e29ddfc6
-- name    : P2M_Formalism_MainNotions_S_Gauge_reindex_mul__e660e29ddfc6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:03:36.219065+00:00
-- url     : https://prove2.me/theorems/974f6ba6-c4ae-55a6-851a-cfde289c21f8
-- title:
--   P2 M Formalism Main Notions S Gauge reindex mul  e660e29ddfc6: P2 M Formalism Main Notions S Gauge reindex mul  e660e29ddfc6
-- statement:
--   The P2 M Formalism Main Notions S Gauge reindex mul  e660e29ddfc6 construction uses the P2 M Formalism Main Notions S Gauge reindex mul  e660e29ddfc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L14-L15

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

theorem P2M_Formalism_MainNotions_S_Gauge_reindex_mul__e660e29ddfc6 (e : α ≃ β) (A B : Matrix α α ℂ) : reindex e e (A * B) = reindex e e A * reindex e e B := by sorry

alias «Formalism».«MainNotions».«S».«Gauge».«reindex_mul'» := P2M_Formalism_MainNotions_S_Gauge_reindex_mul__e660e29ddfc6
