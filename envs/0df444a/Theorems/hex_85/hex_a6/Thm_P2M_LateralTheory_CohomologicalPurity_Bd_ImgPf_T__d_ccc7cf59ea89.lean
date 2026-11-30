-- Prove2me | Theorems.hex_85.hex_a6.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__d_ccc7cf59ea89
-- name    : P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__d_ccc7cf59ea89
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:13.499266+00:00
-- url     : https://prove2.me/theorems/85a675ca-886a-527d-a4ab-06829c9bfd56
-- title:
--   P2 M Lateral Theory Cohomological Purity Bd Img Pf T  d ccc7cf59ea89: P2 M Lateral Theory Cohomological Purity Bd Img Pf T  d ccc7cf59ea89
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Bd Img Pf T  d ccc7cf59ea89 construction uses the P2 M Lateral Theory Cohomological Purity Bd Img Pf T  d ccc7cf59ea89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L58-L81

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e2.hex_ca.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
open LateralTheory.CohomologicalPurity.Bd.ImgPf
variable {S R : Type} [CommRing S] [CommRing R] {I : Cx S} {J : Cx R}
  (T0 : ∀ (P : PSh) (s : ℤ), ((free S).obj P ⟶ I.X s) →+ ((free R).obj P ⟶ J.X s))

theorem P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__d_ccc7cf59ea89 (E : Spc) (p p' s : ℤ) (h : p + 1 = p') (φ : ((chains S).obj E).X p' ⟶ I.X s)
    (hn : ∀ (P P' : PSh) (f : P ⟶ P') (s : ℤ) (φ : (free S).obj P' ⟶ I.X s),
      T0 P s ((free S).map f ≫ φ) = (free R).map f ≫ T0 P' s φ) :
    T' T0 E p s (((chains S).obj E).d p p' ≫ φ) = ((chains R).obj E).d p p' ≫ T' T0 E p' s φ := by sorry

alias «LateralTheory».«CohomologicalPurity».«Bd».«ImgPf».«T'_d» := P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__d_ccc7cf59ea89
