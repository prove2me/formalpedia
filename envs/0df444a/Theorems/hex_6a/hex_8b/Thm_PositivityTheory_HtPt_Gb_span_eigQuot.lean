-- Prove2me | Theorems.hex_6a.hex_8b.Thm_PositivityTheory_HtPt_Gb_span_eigQuot
-- name    : PositivityTheory.HtPt.Gb.span_eigQuot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:43:38.074783+00:00
-- url     : https://prove2.me/theorems/6a8bd20d-9b72-54fd-ade3-2878213cd4f0
-- title:
--   Gb: span eig Quot
-- statement:
--   The Gb construction uses the span eig Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeneratesDiffMap.lean#L161-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeneratesDiffMap.lean#L161-L175

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_ea.hex_d2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeneratesDiffMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  {D : HTChart A K c p R N Ω}
  {C O : Type} [Field C] [CommRing O] [Algebra O C] {κ' : O}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
  {φ : A →+* O} {P : HTPoint C O c κ' N V Ω'} {ι : D.om →ₛₗ[φ] Ω'}

theorem PositivityTheory.HtPt.Gb.span_eigQuot {σ : E →+* K} {σ' : E →+* C} {d : A}
    (h1 : ∀ x ∈ D.om, d • eigProj D.ρΩ σ x ∈ D.om)
    (h2 : ∀ (x y : D.om), (y : Ω) = d • eigProj D.ρΩ σ x → ι y = φ d • eigProj P.ρΩ σ' (ι x))
    {X : Submodule A Ω} (hX : X ≤ D.om) {X' : Submodule O Ω'}
    (hs : Submodule.span O (ι '' {x : D.om | (x : Ω) ∈ X}) = X') :
    Submodule.span O (ι '' {y : D.om | ∃ z ∈ eigQuot D.ρΩ σ X, (y : Ω) = d • z}) =
      (eigQuot P.ρΩ σ' X').map (φ d • LinearMap.id) := by sorry
