-- Prove2me | Theorems.hex_b3.hex_72.Thm_LateralTheory_E_LeafCov2Pf_agree_at
-- name    : LateralTheory.E.LeafCov2Pf.agree_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:27.891472+00:00
-- url     : https://prove2.me/theorems/b372ab6d-600d-56c3-ba13-fc62c8a4bb4d
-- title:
--   Leaf Cov2 Pf: agree at
-- statement:
--   The Leaf Cov2 Pf construction uses the agree at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLocOfOpens.lean#L19-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLocOfOpens.lean#L19-L69

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_d4.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_EtLocOfOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov2Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafCov2Pf.agree_at {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B) (hQ : QIso α I)
    (U : (Spec (CommRingCat.of B)).Opens) (hU : IsCompl' I U) (T : Scheme.{0})
    (a b : T ⟶ Spec (CommRingCat.of W))
    (h : a ≫ Spec.map (CommRingCat.ofHom α) = b ≫ Spec.map (CommRingCat.ofHom α)) (t : T)
    (ht : (a ≫ Spec.map (CommRingCat.ofHom α)) t ∉ U) :
    T.fromSpecResidueField t ≫ a = T.fromSpecResidueField t ≫ b := by sorry
