-- Prove2me | Theorems.hex_ad.hex_81.Thm_LateralTheory_EtaleTrace_LSplitPf_Sch_psi
-- name    : LateralTheory.EtaleTrace.LSplitPf.Sch.psi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:38:19.186002+00:00
-- url     : https://prove2.me/theorems/ad81828d-f40a-5e34-a67a-7599abe02b02
-- title:
--   Sch: psi
-- statement:
--   The Sch construction uses the psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LocalSplitting/Cover2.lean#L23-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LocalSplitting/Cover2.lean#L23-L56

import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf
import Definitions.hex_44.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LDblPf
import Definitions.hex_6c.hex_db.Def_Development_EtaleCohomology_EtaleTrace_LocalSplitting_Cover2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSplitPf LateralTheory.EtaleTrace.LSplitPf.Sch

theorem LateralTheory.EtaleTrace.LSplitPf.Sch.psi (R : Type) [CommRing R] {X : Scheme.{0}} (O1 O2 : X.Opens) (hcov : O1 ⊔ O2 = ⊤) (G : Shv R)
    (ψ : (freeP R).obj (yoneda.obj X) ⟶ G.val)
    (hi : (freeP R).map (yoneda.map O1.ι) ≫ ψ = 0) (hj : (freeP R).map (yoneda.map O2.ι) ≫ ψ = 0) : ψ = 0 := by sorry
