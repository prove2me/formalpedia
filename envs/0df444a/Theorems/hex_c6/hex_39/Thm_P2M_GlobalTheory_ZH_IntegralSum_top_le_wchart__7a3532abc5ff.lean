-- Prove2me | Theorems.hex_c6.hex_39.Thm_P2M_GlobalTheory_ZH_IntegralSum_top_le_wchart__7a3532abc5ff
-- name    : P2M_GlobalTheory_ZH_IntegralSum_top_le_wchart__7a3532abc5ff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:04:42.696127+00:00
-- url     : https://prove2.me/theorems/c6399e25-7741-568c-bb08-b87d413c3db9
-- title:
--   P2 M Global Theory ZH Integral Sum top le wchart  7a3532abc5ff: P2 M Global Theory ZH Integral Sum top le wchart  7a3532abc5ff
-- statement:
--   The P2 M Global Theory ZH Integral Sum top le wchart  7a3532abc5ff construction uses the P2 M Global Theory ZH Integral Sum top le wchart  7a3532abc5ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L93-L96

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
variable (c : Sp (OO p) ⟶ u.G.left) (b₀ : Sp (OO p) ⟶ u.D.toPre.P.A.left)
  (ce : ∀ e, Sp (OO p ⧸ u.lev e) ⟶ (thickObj u.V (IsLocalRing.maximalIdeal u.V) e u.G).left)
  (hce : ∀ e, ce e ≫ fGl (IsLocalRing.maximalIdeal u.V) u.G e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ c)
  (hbe : ∀ e, ce e ≫ pGl u.U.toUnifPre e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ b₀)
  {jL : u.U.LG.L.ι} {jM : u.D.toPre.P.L.ι} (hL : ⊤ ≤ c ⁻¹ᵁ u.U.LG.L.U jL) (hM : ⊤ ≤ b₀ ⁻¹ᵁ u.D.toPre.P.L.U jM)
include hce hbe hL hM

theorem P2M_GlobalTheory_ZH_IntegralSum_top_le_wchart__7a3532abc5ff (e : ℕ) :
    ⊤ ≤ (ce e) ⁻¹ᵁ ((u.D.toPre.P.L.pull (u.U.gt e).pG.left).U (fun _ => jM) ⊓
      (u.U.LG.L.pull (fstG (IsLocalRing.maximalIdeal u.V) e u.G).left).U (fun _ => jL)) := by sorry

alias «GlobalTheory».«ZH».«IntegralSum».«top_le_wchart'» := P2M_GlobalTheory_ZH_IntegralSum_top_le_wchart__7a3532abc5ff
