-- Prove2me | Theorems.hex_63.hex_12.Thm_GlobalTheory_DetLine_PeriodFlat_exists_transport_periods
-- name    : GlobalTheory.DetLine.PeriodFlat.exists_transport_periods
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:00:34.52859+00:00
-- url     : https://prove2.me/theorems/63127938-6dc7-5734-8031-bbde69042bed
-- title:
--   Period Flat: exists transport periods
-- statement:
--   The Period Flat construction uses the exists transport periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelRuleSection.lean#L165-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelRuleSection.lean#L165-L224

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_25.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetLineTrivialOfToroidal
import Definitions.hex_e7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVecEquiv
import Definitions.hex_e8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedFibreOfFramedComplexPoint
import Definitions.hex_1d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDerivAt0CompLinear
import Definitions.hex_c7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasMarkingTransportOfCmTypeEmbedding
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentGeometricallyIrreducible
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_e3.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameC
import Definitions.hex_3e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelRuleSection
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.DetLine
open ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows GlobalTheory.DetLine.GoodTransport
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.PeriodFlat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {σ : KA l →+* ℂ} {g₀ : ℕ} {ty : Fin g₀ → (E →+* ℂ)} (Fu : FamilyUnif Xo σ ty) (i : Fin Fu.n)

theorem GlobalTheory.DetLine.PeriodFlat.exists_transport_periods {P P' : (Fu.Di i).La →+ (Fin g₀ → ℂ)} (hP : IsPeriod (Fu.Di i) ty P)
    (hP' : IsPeriod (Fu.Di i) ty P') {y₀ y₀' : Sp ℂ ⟶ Xo.X} (hy : y₀ = Fu.u i P) (hy' : y₀' = Fu.u i P')
    {s s' : Sp ℂ ⟶ Sp (KA l)} {o : Obj D l (baseKA l) s} {o' : Obj D l (baseKA l) s'} (m : ObjMap o Xo.univ y₀)
    (m' : ObjMap o' Xo.univ y₀') {g g' : ℕ} (u : HolUnif o.t.G o.t.PP.L g) (u' : HolUnif o'.t.G o'.t.PP.L g')
    {Hm : Matrix (Fin g) (Fin g) ℂ} {Hm' : Matrix (Fin g') (Fin g') ℂ}
    (h : (Fin g₀ → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (h' : (Fin g₀ → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ))
    (hex : ∀ z, (u.ex (h z)).left ≫ m.toSABMap.φ = (Fu.ex i P z).left) (hΛ : ∀ z, h z ∈ u.Λ ↔ z ∈ P.range)
    (hE : ∀ a b, (herm Hm (h (P a)) (h (P b))).im = (Fu.Di i).EF a b)
    (hex' : ∀ z, (u'.ex (h' z)).left ≫ m'.toSABMap.φ = (Fu.ex i P' z).left) (hΛ' : ∀ z, h' z ∈ u'.Λ ↔ z ∈ P'.range)
    (hE' : ∀ a b, (herm Hm' (h' (P' a)) (h' (P' b))).im = (Fu.Di i).EF a b) :
    ∃ φ, IsTransport o o' u u' Hm Hm' φ ∧ ∀ a, φ (h (P a)) = h' (P' a) := by sorry
