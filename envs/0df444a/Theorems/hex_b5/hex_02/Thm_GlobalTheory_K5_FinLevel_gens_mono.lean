-- Prove2me | Theorems.hex_b5.hex_02.Thm_GlobalTheory_K5_FinLevel_gens_mono
-- name    : GlobalTheory.K5.FinLevel.gens_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:11:54.173128+00:00
-- url     : https://prove2.me/theorems/b5027a8a-0980-55b0-affb-0ca923ee50dd
-- title:
--   Fin Level: gens mono
-- statement:
--   The Fin Level construction uses the gens mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InvariantsFromFiniteLevel.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InvariantsFromFiniteLevel.lean#L57-L59

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_f7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralTraceEqZetaSubOneTopStatement
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantsFromFiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.FinLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.FinLevel.gens_mono (T : Tower p Ω) {m n : ℕ} (h : m ≤ n) : gens T m ⊆ gens T n := by sorry
