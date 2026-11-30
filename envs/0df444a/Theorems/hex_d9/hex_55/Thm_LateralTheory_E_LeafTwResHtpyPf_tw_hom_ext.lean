-- Prove2me | Theorems.hex_d9.hex_55.Thm_LateralTheory_E_LeafTwResHtpyPf_tw_hom_ext
-- name    : LateralTheory.E.LeafTwResHtpyPf.tw_hom_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:48.309768+00:00
-- url     : https://prove2.me/theorems/d955577e-f1fd-5660-8f01-01ee6cb5a119
-- title:
--   Leaf Tw Res Htpy Pf: tw hom ext
-- statement:
--   The Leaf Tw Res Htpy Pf construction uses the tw hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L35-L41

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

theorem LateralTheory.E.LeafTwResHtpyPf.tw_hom_ext (q : ℕ) (i : ℤ) {X : Shv (ZMod q)} (φ ψ : tw q i ⟶ X)
    (h : ∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)), Sec.map φ (twGen i ζ) = Sec.map ψ (twGen i ζ)) : φ = ψ := by sorry
