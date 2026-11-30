-- Prove2me | Theorems.hex_71.hex_71.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__eq_fc7d3536a641
-- name    : P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__eq_fc7d3536a641
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:14.398147+00:00
-- url     : https://prove2.me/theorems/71716e52-1866-5f59-9f16-f22d530eadb2
-- title:
--   P2 M Lateral Theory Cohomological Purity Bd Img Pf T  eq fc7d3536a641: P2 M Lateral Theory Cohomological Purity Bd Img Pf T  eq fc7d3536a641
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Bd Img Pf T  eq fc7d3536a641 construction uses the P2 M Lateral Theory Cohomological Purity Bd Img Pf T  eq fc7d3536a641 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L20-L30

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

theorem P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__eq_fc7d3536a641 (E : Spc) (k : ℕ) (s : ℤ) (φ : ((chains S).obj E).X (-(k : ℤ)) ⟶ I.X s) :
    T' T0 E (-(k : ℤ)) s φ = (chainsXIso R E k).hom ≫ T0 _ s ((chainsXIso S E k).inv ≫ φ) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Bd».«ImgPf».«T'_eq» := P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__eq_fc7d3536a641
