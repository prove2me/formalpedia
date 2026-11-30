-- Prove2me | Theorems.hex_63.hex_09.Thm_LateralTheory_E_BaseIntPf_bij_of_flat_surj
-- name    : LateralTheory.E.BaseIntPf.bij_of_flat_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:44.781839+00:00
-- url     : https://prove2.me/theorems/6309f032-505f-5918-a374-cf1acd2749bc
-- title:
--   Base Int Pf: bij of flat surj
-- statement:
--   The Base Int Pf construction uses the bij of flat surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L9-L15

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_77.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_BaseIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.BaseIntPf

theorem LateralTheory.E.BaseIntPf.bij_of_flat_surj {A B : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B] (φ : A ⟶ B)
    [IsLocalHom φ.hom] (hf : φ.hom.Flat) (hs : Function.Surjective φ.hom) : Function.Bijective φ.hom := by sorry
