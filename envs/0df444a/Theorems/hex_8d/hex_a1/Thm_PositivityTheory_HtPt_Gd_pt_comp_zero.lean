-- Prove2me | Theorems.hex_8d.hex_a1.Thm_PositivityTheory_HtPt_Gd_pt_comp_zero
-- name    : PositivityTheory.HtPt.Gd.pt_comp_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:21.350189+00:00
-- url     : https://prove2.me/theorems/8da1ce6a-229a-5c88-a789-3c6c578c9597
-- title:
--   Gd: pt comp zero
-- statement:
--   The Gd construction uses the pt comp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TorusExtensionPairCorrectionEqValueQuotient.lean#L57-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TorusExtensionPairCorrectionEqValueQuotient.lean#L57-L120

import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
import Definitions.hex_b8.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TorusExtensionPairCorrectionEqValueQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd

theorem PositivityTheory.HtPt.Gd.pt_comp_zero : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) [IsAlgClosed C] [CharZero C] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (κ : O) (N : ℕ) (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (Ω : Type) [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω] (P : HTPoint C O c κ N V Ω) (σ : E →+* C) (d π : O) (x : Fin N → O) (w : V), Submodule.span O {algebraMap O C d} = Submodule.span O {y : C | ∃ z ∈ differentIdeal ℤ (𝓞 E), y = σ (z : E)} → w ∈ P.W' σ → (∀ j, ∃ z : O, ∑ l, algebraMap O C (x l) * P.e (d • eigProj P.ρ σ (P.t l)) (P.t j) = P.e w (P.t j) + algebraMap O C (π * z)) → ∃ y ∈ P.omHT σ, ∑ l, x l • eigProj P.ρΩ σ (P.ht (P.t l)) = π • y := by sorry
