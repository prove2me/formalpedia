-- Prove2me | Theorems.hex_82.hex_36.Thm_LateralTheory_CohomologicalPurity_Hz_hens_isUnit_of_sub
-- name    : LateralTheory.CohomologicalPurity.Hz.hens_isUnit_of_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:50.427874+00:00
-- url     : https://prove2.me/theorems/8236a1af-6d9a-5a5d-98a5-ecd2eb1c6a47
-- title:
--   Hz: hens is Unit of sub
-- statement:
--   The Hz construction uses the hens is Unit of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootHensPf.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootHensPf.lean#L17-L21

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Definitions.hex_9d.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootHensPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.hens_isUnit_of_sub {B : Type} [CommRing B] (J : Ideal B) (hJ : J ≤ Ideal.jacobson ⊥) (x y : B)
    (hxy : x - y ∈ J) (hy : IsUnit (Ideal.Quotient.mk J y)) : IsUnit x := by sorry
