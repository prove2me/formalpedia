-- Prove2me | Theorems.hex_6f.hex_66.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__map_485778b66525
-- name    : P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__map_485778b66525
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:12.721575+00:00
-- url     : https://prove2.me/theorems/6f667f51-1242-50da-a5af-e8089da83f9a
-- title:
--   P2 M Lateral Theory Cohomological Purity Bd Img Pf T  map 485778b66525: P2 M Lateral Theory Cohomological Purity Bd Img Pf T  map 485778b66525
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Bd Img Pf T  map 485778b66525 construction uses the P2 M Lateral Theory Cohomological Purity Bd Img Pf T  map 485778b66525 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L83-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L83-L103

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

theorem P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__map_485778b66525 (E E' : Spc) (f : E ⟶ E') (p s : ℤ) (φ : ((chains S).obj E').X p ⟶ I.X s)
    (hn : ∀ (P P' : PSh) (f : P ⟶ P') (s : ℤ) (φ : (free S).obj P' ⟶ I.X s),
      T0 P s ((free S).map f ≫ φ) = (free R).map f ≫ T0 P' s φ) :
    T' T0 E p s (((chains S).map f).f p ≫ φ) = ((chains R).map f).f p ≫ T' T0 E' p s φ := by sorry

alias «LateralTheory».«CohomologicalPurity».«Bd».«ImgPf».«T'_map» := P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__map_485778b66525
