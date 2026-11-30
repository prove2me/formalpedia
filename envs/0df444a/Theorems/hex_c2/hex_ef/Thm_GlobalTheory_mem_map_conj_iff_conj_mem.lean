-- Prove2me | Theorems.hex_c2.hex_ef.Thm_GlobalTheory_mem_map_conj_iff_conj_mem
-- name    : GlobalTheory.mem_map_conj_iff_conj_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:50.695355+00:00
-- url     : https://prove2.me/theorems/c2ef4b09-4024-40dc-b342-84e7da509b54
-- title:
--   Global Theory: mem map conj iff conj mem
-- statement:
--   The Global Theory construction uses the mem map conj iff conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasureRealDoubleCosetEqRelIndexConjMul.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasureRealDoubleCosetEqRelIndexConjMul.lean#L6-L12

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_df.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureRealDoubleCosetEqRelIndexConjMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory

theorem GlobalTheory.mem_map_conj_iff_conj_mem {G : Type} [Group G] (J : Subgroup G) (g x : G) :
    x ∈ J.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ J := by sorry
