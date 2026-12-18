-- Prove2me | Theorems.hex_87.hex_ea.Thm_GlobalTheory_MapDescent_exists_generators
-- name    : GlobalTheory.MapDescent.exists_generators
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:54:03.693881+00:00
-- url     : https://prove2.me/theorems/87ea0e1b-d304-53c0-94a1-b502ee586f3b
-- title:
--   Map Descent: exists generators
-- statement:
--   The Map Descent construction uses the exists generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L89-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L89-L123

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_98.hex_4f.Thm_GlobalTheory_CMSpreadCompare_exists_generators
import Theorems.hex_ce.hex_d4.Thm_GlobalTheory_ZH_MinorModel_exists_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.MapDescent

theorem GlobalTheory.MapDescent.exists_generators {B : Type} [CommRing B] [IsDomain B] {h : ℕ} {ϖ : B} (P : Submodule B (Fin h → B))
    [Module.Finite B P] [Module.Projective B P] (h0 : ϖ ≠ 0) (hb : baseOf ϖ h ≤ P) :
    ∃ (n : ℕ) (u : Fin n → P) (T : Set B), T.Finite ∧ ∀ (A' : Type) [CommRing A'] (g : A' →+* B) (π' : A'), g π' = ϖ →
      (∀ x : A', g π' ∣ g x → π' ∣ x) → T ⊆ Set.range g → ∀ x : Fin h → A', piMap g (Fin h) x ∈ P →
        ∃ c : Fin n → A', piMap g (Fin h) x = ∑ i, g (c i) • (u i).1 := by sorry
