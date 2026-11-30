-- Prove2me | Theorems.hex_59.hex_06.Thm_GlobalTheory_T_etaleCohomology_prod_ring_projections_bijective
-- name    : GlobalTheory.T.etaleCohomology_prod_ring_projections_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:39:47.766143+00:00
-- url     : https://prove2.me/theorems/59064fb1-edd8-501e-88f0-e0e6643156f4
-- title:
--   T: etale Cohomology prod ring projections bijective
-- statement:
--   The T construction uses the etale Cohomology prod ring projections bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyProdRingProjectionsBijectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyProdRingProjectionsBijectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_2e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleCohomology_prod_ring_projections_bijective : ∀ (q : ℕ) (A B : Type) [CommRing A] [CommRing B] (n i : ℤ), Function.Bijective (fun x : Ht q (sp (A × B)) n i => (pull _ (spMap (RingHom.fst A B)) _ _ x, pull _ (spMap (RingHom.snd A B)) _ _ x)) := by sorry
