-- Prove2me | Theorems.hex_79.hex_09.Thm_GlobalTheory_HTLagr_fil_lagrangian
-- name    : GlobalTheory.HTLagr.fil_lagrangian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:28:52.573419+00:00
-- url     : https://prove2.me/theorems/7909519e-6cc6-5e17-9afe-430294c29757
-- title:
--   HTLagr: fil lagrangian
-- statement:
--   The HTLagr construction uses the fil lagrangian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FilLagrangianOfLocal.lean#L68-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FilLagrangianOfLocal.lean#L68-L93

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationOfOrthogonalPerfectPairing
import Definitions.hex_c3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationsOrthogonalLineBundlePairingProdu
import Definitions.hex_cc.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamLocallyFreeHodgeDegenerates
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_31.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilLagrangianOfLocal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLagr

theorem GlobalTheory.HTLagr.fil_lagrangian : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R]
    (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ) (C₀ : Type) [CommRing C₀] (s : Sp C₀ ⟶ Sp R) (o₀ : GlobalTheory.UPel.HT.Obj b N s)
    (φ' : HdR o₀.A →ₗ[C₀] HdR o₀.A →ₗ[C₀] C₀), (∃ g : ℕ, SmoothOfRelativeDimension g o₀.A.hom) →
    GlobalTheory.AbDual.IsCorrForm (dp0 C₀) (𝟙 _) o₀.A o₀.A o₀.P φ' →
    (∀ x ∈ Fil o₀.A, ∀ y ∈ Fil o₀.A, φ' x y = 0) ∧ ∀ x, (∀ y ∈ Fil o₀.A, φ' x y = 0) → x ∈ Fil o₀.A := by sorry
