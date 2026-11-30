-- Prove2me | Theorems.hex_c2.hex_78.Thm_LateralTheory_E_LeafTwResHtpyPf_sh_ext
-- name    : LateralTheory.E.LeafTwResHtpyPf.sh_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:47.929546+00:00
-- url     : https://prove2.me/theorems/c2787ac2-bb99-59e2-90a7-e62a2b377e8e
-- title:
--   Leaf Tw Res Htpy Pf: sh ext
-- statement:
--   The Leaf Tw Res Htpy Pf construction uses the sh ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L28-L33

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_7c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwResHtpyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwResHtpyPf

theorem LateralTheory.E.LeafTwResHtpyPf.sh_ext {R : Type} [CommRing R] {P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} {X : Shv R}
    (φ ψ : (presheafToSheaf Scheme.etaleTopology.{0} _).obj P ⟶ X)
    (h : toSheafify Scheme.etaleTopology.{0} P ≫ φ.hom = toSheafify Scheme.etaleTopology.{0} P ≫ ψ.hom) : φ = ψ := by sorry
