-- Prove2me | Theorems.hex_99.hex_63.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_unipotent_conj_index_holds
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.unipotent_conj_index_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:27:01.645087+00:00
-- url     : https://prove2.me/theorems/9963b7f1-d511-58df-8acd-ff2f22cd308c
-- title:
--   Relative Index Flags: unipotent conj index holds
-- statement:
--   The Relative Index Flags construction uses the unipotent conj index holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/UnipotentConjIndexHolds.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/UnipotentConjIndexHolds.lean#L7-L9

import Mathlib
import Definitions.hex_fd.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_Development
import Definitions.hex_40.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_RelIndexUnipotentConjSymm
import Definitions.hex_8b.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_UnipotentConjIndexHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.unipotent_conj_index_holds (n : ℕ) (K : Type*) [Field K] : UniConjIdx n K := by sorry
