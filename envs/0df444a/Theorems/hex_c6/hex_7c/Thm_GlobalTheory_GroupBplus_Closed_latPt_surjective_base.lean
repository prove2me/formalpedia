-- Prove2me | Theorems.hex_c6.hex_7c.Thm_GlobalTheory_GroupBplus_Closed_latPt_surjective_base
-- name    : GlobalTheory.GroupBplus.Closed.latPt_surjective_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:37.969245+00:00
-- url     : https://prove2.me/theorems/c67cbbae-1565-5542-8e4e-f40aa4effc82
-- title:
--   Closed: lat Pt surjective base
-- statement:
--   The Closed construction uses the lat Pt surjective base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMapsEqOfEqualPairings.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMapsEqOfEqualPairings.lean#L23-L29

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_d3.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapsEqOfEqualPairings
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {k : Type} [Field k]
  {t : SAB H (Sp k)} {p : ℕ} [Fact p.Prime] {GG : PDivGroup p k}

theorem GlobalTheory.GroupBplus.Closed.latPt_surjective_base (tw : GG.TorsionTower t.G) (I : GeomTate Dw t) (n : ℕ) :
    Function.Surjective (latPt tw I n) := by sorry
