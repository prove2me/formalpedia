-- Prove2me | Theorems.hex_76.hex_01.Thm_LateralTheory_E_LeafExcRingPf_preim_eq
-- name    : LateralTheory.E.LeafExcRingPf.preim_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:24.731133+00:00
-- url     : https://prove2.me/theorems/7601e9e1-fe40-505a-add0-a1f4cac3236c
-- title:
--   Leaf Exc Ring Pf: preim eq
-- statement:
--   The Leaf Exc Ring Pf construction uses the preim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingPf.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingPf.lean#L24-L30

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf
open LateralTheory.E.t_E6Cut

theorem LateralTheory.E.LeafExcRingPf.preim_eq {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B)
    (U : (Spec (CommRingCat.of B)).Opens) (U' : (Spec (CommRingCat.of W)).Opens)
    (hU : IsCompl' I U) (hU' : IsCompl' (I.map α) U') : U' = Spec.map (CommRingCat.ofHom α) ⁻¹ᵁ U := by sorry
