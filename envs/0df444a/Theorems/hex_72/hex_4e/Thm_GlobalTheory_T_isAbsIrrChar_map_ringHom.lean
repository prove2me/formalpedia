-- Prove2me | Theorems.hex_72.hex_4e.Thm_GlobalTheory_T_isAbsIrrChar_map_ringHom
-- name    : GlobalTheory.T.isAbsIrrChar_map_ringHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:32:20.155501+00:00
-- url     : https://prove2.me/theorems/724efb7a-0805-544a-8923-3ffd99ecb4b0
-- title:
--   T: is Abs Irr Char map ring Hom
-- statement:
--   The T construction uses the is Abs Irr Char map ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsIrrCharMapRingHomStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsIrrCharMapRingHomStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAbsIrrCharMapRingHom
import Mathlib
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_a6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAbsIrrCharMapRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAbsIrrChar_map_ringHom : ∀ {K K' G : Type} [Field K] [Field K'] [CharZero K] [CharZero K'] [Group G] [Fintype G] (φ : K →+* K') (χ : G → K), IsAbsIrrChar χ → IsAbsIrrChar (fun g => φ (χ g)) := by sorry
