-- Prove2me | Theorems.hex_b1.hex_8f.Thm_GlobalTheory_HeckePointLaw_exists_basis_image
-- name    : GlobalTheory.HeckePointLaw.exists_basis_image
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:31:00.566854+00:00
-- url     : https://prove2.me/theorems/b18f38c5-ca4d-5f56-8fd4-816d46b105f2
-- title:
--   Hecke Point Law: exists basis image
-- statement:
--   The Hecke Point Law construction uses the exists basis image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckePointLawsOfTransport.lean#L147-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckePointLawsOfTransport.lean#L147-L193

import Mathlib
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHkIsogEtaleUnique
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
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
open GlobalTheory GlobalTheory.HeckePointLaw
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {Ω : Type} [Field Ω]
variable {x x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'}

theorem GlobalTheory.HeckePointLaw.exists_basis_image {c : Coeff l} [Algebra c.F Ω] (h : IsLinHom Ψ) [Etale Ψ] {p : ℕ} (hp : (p : Ω) ≠ 0)
    (τ : E →+* ℂ) {m : ℕ} (u : Fin m → (Sp (DualNumber Ω) ⟶ Xo.univ.t.G.left)) (tan : ∀ i, IsTanAt x (u i))
    (eig : ∀ i, IsEigAt c τ (u i))
    (basis : ∀ w, IsTanAt x w → IsEigAt c τ w → ∃! a : Fin m → Ω, IsCombAt x u a w) :
    ∃ u' : Fin m → (Sp (DualNumber Ω) ⟶ Xo.univ.t.G.left), (∀ i, IsLieImg p Ψ (u i) (u' i)) ∧
      (∀ i, IsEigAt c τ (u' i)) ∧ ∀ w, IsTanAt x' w → IsEigAt c τ w → ∃! a : Fin m → Ω, IsCombAt x' u' a w := by sorry
