-- Prove2me | Theorems.hex_ac.hex_66.Thm_GlobalTheory_Mem_exists_modulus_bb_disjoint
-- name    : GlobalTheory.Mem.exists_modulus_bb_disjoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:12:55.23477+00:00
-- url     : https://prove2.me/theorems/ac66822b-102a-546e-be85-ba38a9a9bd8a
-- title:
--   Mem: exists modulus bb disjoint
-- statement:
--   The Mem construction uses the exists modulus bb disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModulusBbDisjoint.lean#L57-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModulusBbDisjoint.lean#L57-L90

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.exists_modulus_bb_disjoint : ∀ (r g0 m : ℕ), g0.Prime → m ≠ 0 → ∃ M N : ℕ, M ≠ 0 ∧ m ∣ M ∧
    ∀ g1 : ℕ, g1.Prime → N < g1 → g1 ≡ (1 + M) ^ 2 [MOD M ^ 2] →
      Disjoint (Formalism.CyclotomicNorms.BB r g0) (Formalism.CyclotomicNorms.BB r g1) := by sorry
