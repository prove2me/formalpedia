-- Prove2me | Theorems.hex_d5.hex_53.Thm_GlobalTheory_iSup_stable_inf_typeSpace
-- name    : GlobalTheory.iSup_stable_inf_typeSpace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:22.478705+00:00
-- url     : https://prove2.me/theorems/d553fea2-d4f6-4c76-9050-8bde4d60ffc1
-- title:
--   Global Theory: i Sup stable inf type Space
-- statement:
--   The Global Theory construction uses the i Sup stable inf type Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ISupStableInfTypeSpace.lean#L7-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ISupStableInfTypeSpace.lean#L7-L60

import Mathlib
import Definitions.hex_06.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupStableInfTypeSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Classical

theorem GlobalTheory.iSup_stable_inf_typeSpace {G E C : Type} [Group G] [Fintype G] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (P : Subgroup G) (ψ : P →* ℂˣ) (U : C → Submodule ℂ E) (S : C → Prop)
    (hU : ∀ c g, (U c).map (ρ g) ≤ U c) :
    (⨆ (c : C) (_ : S c), U c) ⊓
        (⨅ h : P, LinearMap.ker (ρ (h : G) - ((ψ h : ℂˣ) : ℂ) • LinearMap.id)) =
      ⨆ (c : C) (_ : S c), U c ⊓
        (⨅ h : P, LinearMap.ker (ρ (h : G) - ((ψ h : ℂˣ) : ℂ) • LinearMap.id)) := by sorry
