-- Prove2me | Theorems.hex_b1.hex_9e.Thm_GlobalTheory_T_heisenberg_preserves_schwartz_bruhat
-- name    : GlobalTheory.T.heisenberg_preserves_schwartz_bruhat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:55.028307+00:00
-- url     : https://prove2.me/theorems/b19eee76-b32c-5c9c-86e1-ff490f6f00cb
-- title:
--   T: heisenberg preserves schwartz bruhat
-- statement:
--   The T construction uses the heisenberg preserves schwartz bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergPreservesSchwartzBruhatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergPreservesSchwartzBruhatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhat
import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heisenberg_preserves_schwartz_bruhat : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ψ : AddChar (AF F) ℂ), Continuous ψ → ∀ (a b : κ → Af F), ∀ g ∈ SB (κ → Af F), heisFin F ψ a b g ∈ SB (κ → Af F) := by sorry
