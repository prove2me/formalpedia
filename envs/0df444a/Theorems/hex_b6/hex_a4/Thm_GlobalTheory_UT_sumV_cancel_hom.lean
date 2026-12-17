-- Prove2me | Theorems.hex_b6.hex_a4.Thm_GlobalTheory_UT_sumV_cancel_hom
-- name    : GlobalTheory.UT.sumV_cancel_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:12:40.272292+00:00
-- url     : https://prove2.me/theorems/b6a4035c-8096-5b18-8498-a089992ca0e2
-- title:
--   UT: sum V cancel hom
-- statement:
--   The UT construction uses the sum V cancel hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedConvolutionCancelInjectiveLatticeHom.lean#L86-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedConvolutionCancelInjectiveLatticeHom.lean#L86-L166

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_7a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMapDomainMul
import Definitions.hex_bc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedConvolutionCancelInjectiveLatticeHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory GlobalTheory.UT

theorem GlobalTheory.UT.sumV_cancel_hom : ∀ (F : Type) [Field F] (v : AddValuation F (WithTop ℚ)) (X X' : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X'] (h : X' →+ X), Function.Injective h → ∀ (A₁ A₂ B₁ B₂ : X' → F) (C₁ C₂ : X → F), NullV v A₁ → NullV v A₂ → NullV v B₁ → NullV v B₂ → NullV v C₁ → NullV v C₂ → (∀ α, SumV v (fun p : {p : X' × X // h p.1 + p.2 = α} => A₁ p.1.1 * C₂ p.1.2 - A₂ p.1.1 * C₁ p.1.2) 0) → (∀ α, SumV v (fun p : {p : X' × X // h p.1 + p.2 = α} => B₁ p.1.1 * C₂ p.1.2 - B₂ p.1.1 * C₁ p.1.2) 0) → C₂ ≠ 0 → ∀ α, SumV v (fun χ : X' => B₁ χ * A₂ (α - χ) - B₂ χ * A₁ (α - χ)) 0 := by sorry
