-- Prove2me | Theorems.hex_d6.hex_2d.Thm_GlobalTheory_CompanionTheory_PerfN_QIsoAt_transport
-- name    : GlobalTheory.CompanionTheory.PerfN.QIsoAt.transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:11.03034+00:00
-- url     : https://prove2.me/theorems/d62d1ad2-5764-50e7-911c-50f831fb481e
-- title:
--   QIso At: transport
-- statement:
--   The QIso At construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteChains.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteChains.lean#L14-L29

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_03.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyProjectorComplexBoundedStatement
import Definitions.hex_d7.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjectorStatement
import Definitions.hex_e6.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteChains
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfN

theorem GlobalTheory.CompanionTheory.PerfN.QIsoAt.transport {R A₀ A₁ A₂ B₀ B₁ B₂ B₀' B₁' B₂' : Type} [CommRing R] [AddCommGroup A₀] [AddCommGroup A₁]
    [AddCommGroup A₂] [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₀'] [AddCommGroup B₁']
    [AddCommGroup B₂'] [Module R A₀] [Module R A₁] [Module R A₂] [Module R B₀] [Module R B₁] [Module R B₂]
    [Module R B₀'] [Module R B₁'] [Module R B₂'] {a₀ : A₀ →ₗ[R] A₁} {a₁ : A₁ →ₗ[R] A₂} {b₀ : B₀ →ₗ[R] B₁}
    {b₁ : B₁ →ₗ[R] B₂} {b₀' : B₀' →ₗ[R] B₁'} {b₁' : B₁' →ₗ[R] B₂'} {f : A₁ →ₗ[R] B₁}
    (v₀ : B₀ →ₗ[R] B₀') (v₁ : B₁ →ₗ[R] B₁') (v₂ : B₂ →ₗ[R] B₂')
    (s₀ : Function.Surjective v₀) (s₁ : Function.Bijective v₁) (s₂ : Function.Injective v₂)
    (c₀ : ∀ x, v₁ (b₀ x) = b₀' (v₀ x)) (c₁ : ∀ x, v₂ (b₁ x) = b₁' (v₁ x))
    (H : QIsoAt a₀ a₁ b₀ b₁ f) : QIsoAt a₀ a₁ b₀' b₁' (v₁ ∘ₗ f) := by sorry
