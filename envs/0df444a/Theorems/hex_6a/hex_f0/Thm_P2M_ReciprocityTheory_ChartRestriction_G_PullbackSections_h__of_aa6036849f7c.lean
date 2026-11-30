-- Prove2me | Theorems.hex_6a.hex_f0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_aa6036849f7c
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_aa6036849f7c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:25:07.786147+00:00
-- url     : https://prove2.me/theorems/6af0ad06-e97d-50c8-90f7-1117d52b37aa
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of aa6036849f7c: P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of aa6036849f7c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of aa6036849f7c construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of aa6036849f7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeB.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeB.lean#L64-L75

import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Definitions.hex_0e.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X)

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_aa6036849f7c (s0 : LB.Sec (PPx x)) (y : (tB ψ x).G.left) (j : PUnit → Xo.univ.t.PP.L.ι)
    (k : PUnit → PUnit → Xo.univ.t.PP.L.ι) (hj : (mB ψ x).φ y ∈ (tA x).PP.L.U j) (hk : y ∈ (tB ψ x).PP.L.U k) :
    gs (mB ψ x).φ y _ ((θA x s0).f j) =
      (gw (idIso ((tA x).PP.L.pull (mB ψ x).φ)) (𝟙 _) y j k).val * gs (𝟙 _) y _ ((σB ψ x s0).f k) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«hσ_of» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_aa6036849f7c
