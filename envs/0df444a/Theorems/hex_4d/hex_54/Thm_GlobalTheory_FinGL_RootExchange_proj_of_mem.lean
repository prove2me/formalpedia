-- Prove2me | Theorems.hex_4d.hex_54.Thm_GlobalTheory_FinGL_RootExchange_proj_of_mem
-- name    : GlobalTheory.FinGL.RootExchange.proj_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:14:28.518238+00:00
-- url     : https://prove2.me/theorems/4d5409e8-0efd-5556-b5b7-8d42d3ba98d7
-- title:
--   Root Exchange: proj of mem
-- statement:
--   The Root Exchange construction uses the proj of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L48-L55

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FinGL.RootExchange.proj_of_mem (τ : Representation ℂ G V) (A : Subgroup G) [Fintype A] (χ : G → ℂ)
    (hχ : ∀ x ∈ A, ∀ y ∈ A, χ (x * y) = χ x * χ y) (h1 : χ 1 = 1) {v : V} (hv : v ∈ eig τ A χ) :
    proj τ A χ v = (Fintype.card A : ℂ) • v := by sorry
