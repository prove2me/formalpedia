-- Prove2me | Theorems.hex_89.hex_97.Thm_LateralTheory_CohomologicalPurity_Thom_off_le_C
-- name    : LateralTheory.CohomologicalPurity.Thom.off_le_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:17.35151+00:00
-- url     : https://prove2.me/theorems/8997120b-c1ca-5759-ab64-dae57ec3a3c9
-- title:
--   Thom: off le C
-- statement:
--   The Thom construction uses the off le C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRepPf.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRepPf.lean#L28-L36

import Definitions.hex_0e.hex_15.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailPf
import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.off_le_C (A : Type) [CommRing A] (I : Ideal A) : off (Polynomial A) (I.map Polynomial.C) ≤
    Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ⁻¹ᵁ off A I := by sorry
