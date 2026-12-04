-- Prove2me | Theorems.hex_d8.hex_e0.Thm_P2M_GlobalTheory_ZH_IntegralSum_comp_O__id_0557edcb58eb
-- name    : P2M_GlobalTheory_ZH_IntegralSum_comp_O__id_0557edcb58eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:42:12.402967+00:00
-- url     : https://prove2.me/theorems/d8e0bcc5-0e66-5e24-a391-e4b4df5c5ed7
-- title:
--   P2 M Global Theory ZH Integral Sum comp O  id 0557edcb58eb: P2 M Global Theory ZH Integral Sum comp O  id 0557edcb58eb
-- statement:
--   The P2 M Global Theory ZH Integral Sum comp O  id 0557edcb58eb construction uses the P2 M Global Theory ZH Integral Sum comp O  id 0557edcb58eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L150-L152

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

theorem P2M_GlobalTheory_ZH_IntegralSum_comp_O__id_0557edcb58eb {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) {T : Over (Spec (CommRingCat.of R))}
    (x : T ⟶ D.P.A) (χ : D.X) (k : Fin 4) : x.left ≫ D.Oφ (𝟙 D.P.A) χ k = D.Oφ x χ k := by sorry

alias «GlobalTheory».«ZH».«IntegralSum».«comp_Oφ_id» := P2M_GlobalTheory_ZH_IntegralSum_comp_O__id_0557edcb58eb
