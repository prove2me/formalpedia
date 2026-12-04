-- Prove2me | Theorems.hex_71.hex_29.Thm_LateralTheory_E_LeafProjModelPfImm_exists_finset_adjoin_laurent_preimage
-- name    : LateralTheory.E.LeafProjModelPfImm.exists_finset_adjoin_laurent_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:38.783866+00:00
-- url     : https://prove2.me/theorems/71297a0b-404a-522e-a84f-ef36c35f65c4
-- title:
--   Leaf Proj Model Pf Imm: exists finset adjoin laurent preimage
-- statement:
--   The Leaf Proj Model Pf Imm construction uses the exists finset adjoin laurent preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L18-L37

import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_53.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPfImm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPfImm

theorem LateralTheory.E.LeafProjModelPfImm.exists_finset_adjoin_laurent_preimage {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (hf : Function.Surjective f) (v : Fin (n + 1) → A) (hv0 : v 0 = 1)
    (hvs : ∀ j, v j.succ = f (X j)) (hv : Ideal.span (Set.range v) = ⊤) (W : (Sp A).Opens) (hW : W = ⊤)
    (h : W ≤ pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0) :
    Function.Surjective (eval₂Hom (baseRingHom (pt (algebraMap k A) v hv ≫ PSpace.str k n) W).hom
      (pullRatio (pt (algebraMap k A) v hv) W 0 h)) := by sorry
