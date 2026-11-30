-- Prove2me | Theorems.hex_73.hex_3b.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__pos_91974c1e9309
-- name    : P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__pos_91974c1e9309
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:17.808002+00:00
-- url     : https://prove2.me/theorems/733be921-920f-562e-9cef-862cdd76d626
-- title:
--   P2 M Lateral Theory Cohomological Purity Bd Img Pf T  pos 91974c1e9309: P2 M Lateral Theory Cohomological Purity Bd Img Pf T  pos 91974c1e9309
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Bd Img Pf T  pos 91974c1e9309 construction uses the P2 M Lateral Theory Cohomological Purity Bd Img Pf T  pos 91974c1e9309 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L32-L34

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

theorem P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__pos_91974c1e9309 (E : Spc) (p s : ℤ) (hp : 0 < p) : T' T0 E p s = 0 := by sorry

alias «LateralTheory».«CohomologicalPurity».«Bd».«ImgPf».«T'_pos» := P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__pos_91974c1e9309
