-- Prove2me | Theorems.hex_67.hex_d8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_2c2bf2085ab4
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_2c2bf2085ab4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:26:28.271852+00:00
-- url     : https://prove2.me/theorems/67d8f8fb-dc31-597c-836c-3237efc7f037
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of 2c2bf2085ab4: P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of 2c2bf2085ab4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of 2c2bf2085ab4 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections h  of 2c2bf2085ab4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeB.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeB.lean#L51-L62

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

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_2c2bf2085ab4 (s0 : LB.Sec (PPx x)) (hgen : ∀ s' : LB.Sec (PPx x), ∃! a : S, ∀ i, s'.f i = scal x a i * s0.f i)
    (σ : LB.Sec (tA x).PP.L) : ∃ a : S, ∀ i, σ.f i = constFn (tA x).G.hom _ a * (θA x s0).f i := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«hθ_of» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_2c2bf2085ab4
