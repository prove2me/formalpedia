-- Prove2me | Theorems.hex_4c.hex_79.Thm_Formalism_L2_NG_exists_level_multiset
-- name    : Formalism.L2.NG.exists_level_multiset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T18:11:11.418124+00:00
-- url     : https://prove2.me/theorems/4c79a258-2619-4ef3-b55a-5a310486af6d
-- title:
--   NG: exists level multiset
-- statement:
--   The NG construction uses the exists level multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/DefsLab.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/DefsLab.lean#L50-L60

import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_7b.hex_da.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.NG
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.NG.exists_level_multiset (s : Multiset (Formalism.CyclotomicNorms.Fbar p)) (hs : (0 : Formalism.CyclotomicNorms.Fbar p) ∉ s) :
    ∃ d, 0 < d ∧ ∀ x ∈ s, x ^ (p ^ d - 1) = 1 := by sorry
