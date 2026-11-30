-- Prove2me | Theorems.hex_cd.hex_89.Thm_GlobalTheory_EtC_ArtCoh_ht_subsingleton_of_subsingleton
-- name    : GlobalTheory.EtC.ArtCoh.ht_subsingleton_of_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:39:51.753888+00:00
-- url     : https://prove2.me/theorems/cd89dcba-1c13-5df3-88cf-7e69d505bdcd
-- title:
--   Art Coh: ht subsingleton of subsingleton
-- statement:
--   The Art Coh construction uses the ht subsingleton of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionToSiegelDomain.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionToSiegelDomain.lean#L30-L40

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionToSiegelDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ArtCoh

theorem GlobalTheory.EtC.ArtCoh.ht_subsingleton_of_subsingleton (q : ℕ) (Z : Type) [CommRing Z] [Subsingleton Z] (n i : ℤ) :
    Subsingleton (Ht q (sp Z) n i) := by sorry
