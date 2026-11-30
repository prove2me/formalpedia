-- Prove2me | Theorems.hex_9e.hex_1a.Thm_GlobalTheory_T_integrableOn_periodic_fundamental_domain
-- name    : GlobalTheory.T.integrableOn_periodic_fundamental_domain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:03.163286+00:00
-- url     : https://prove2.me/theorems/9e1a7f9c-8768-5b50-9c30-ccad08850cba
-- title:
--   T: integrable On periodic fundamental domain
-- statement:
--   The T construction uses the integrable On periodic fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPeriodicFundamentalDomainStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPeriodicFundamentalDomainStatement.lean#L10-L11

import Mathlib
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomain
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_62.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrableOn_periodic_fundamental_domain : ∀ {g : ℕ} {V : Type} [NormedAddCommGroup V] (M : Submodule ℤ (Fl g)), IsLat M → ∀ (D : Set (Fl g)), IsAddFundamentalDomain M D volume → ∀ (φ : Fl g → V), Continuous φ → (∀ l ∈ M, ∀ x, φ (x + l) = φ x) → IntegrableOn φ D := by sorry
