-- Prove2me | Theorems.hex_ae.hex_5c.Thm_P2M_GlobalTheory_ZH_IntegralSum_level_O__a9c94c350561
-- name    : P2M_GlobalTheory_ZH_IntegralSum_level_O__a9c94c350561
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:04:40.05623+00:00
-- url     : https://prove2.me/theorems/ae5cf662-9c74-5017-9509-8e27040118b0
-- title:
--   P2 M Global Theory ZH Integral Sum level O  a9c94c350561: P2 M Global Theory ZH Integral Sum level O  a9c94c350561
-- statement:
--   The P2 M Global Theory ZH Integral Sum level O  a9c94c350561 construction uses the P2 M Global Theory ZH Integral Sum level O  a9c94c350561 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L154-L159

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteValues
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_84.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.IntegralSum
open GlobalTheory.FormalValue Filter Topology ReciprocityTheory.ChartRestriction.G.DVR
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)

theorem P2M_GlobalTheory_ZH_IntegralSum_level_O__a9c94c350561 (b₀ : Sp (OO p) ⟶ u.D.toPre.P.A.left) {e : ℕ}
    (ce : Sp (OO p ⧸ u.lev e) ⟶ (thickObj u.V (IsLocalRing.maximalIdeal u.V) e u.G).left)
    (hbe : ce ≫ pGl u.U.toUnifPre e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ b₀) (χ : u.D.toPre.X) (i : Fin 4) :
    ce ≫ Oφl u.U.toUnifPre e χ i = spMap (Ideal.Quotient.mk (u.lev e)) ≫ b₀ ≫ u.D.toPre.Oφ (𝟙 _) χ i := by sorry

alias «GlobalTheory».«ZH».«IntegralSum».«level_Oφ» := P2M_GlobalTheory_ZH_IntegralSum_level_O__a9c94c350561
