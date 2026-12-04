-- Prove2me | Theorems.hex_4b.hex_f5.Thm_GlobalTheory_HeckePointLawRing_exists_basis_image
-- name    : GlobalTheory.HeckePointLawRing.exists_basis_image
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:37:44.813776+00:00
-- url     : https://prove2.me/theorems/4bf51c4d-82a2-58d9-af2f-73873c0bc94c
-- title:
--   Hecke Point Law Ring: exists basis image
-- statement:
--   The Hecke Point Law Ring construction uses the exists basis image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EtaleLinearHomFramedPointEigenbases.lean#L153-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EtaleLinearHomFramedPointEigenbases.lean#L153-L198

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_57.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaleLinearHomFramedPointEigenbases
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
open GlobalTheory GlobalTheory.HeckePointLawRing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {T : Type} [CommRing T]
variable {x x' : Sp T ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'}

theorem GlobalTheory.HeckePointLawRing.exists_basis_image {c : Coeff l} [Algebra c.F T] (h : IsLinHom Ψ) [Etale Ψ] {p : ℕ} {q : T}
    (hq : q * p = 1) (τ : E →+* ℂ) {m : ℕ} (u : Fin m → (Sp (DualNumber T) ⟶ Xo.univ.t.G.left))
    (tan : ∀ i, IsTanAt x (u i)) (eig : ∀ i, IsEigAt c τ (u i))
    (basis : ∀ w, IsTanAt x w → IsEigAt c τ w → ∃! a : Fin m → T, IsCombAt x u a w) :
    ∃ u' : Fin m → (Sp (DualNumber T) ⟶ Xo.univ.t.G.left), (∀ i, IsLieImg p Ψ (u i) (u' i)) ∧
      (∀ i, IsEigAt c τ (u' i)) ∧ ∀ w, IsTanAt x' w → IsEigAt c τ w → ∃! a : Fin m → T, IsCombAt x' u' a w := by sorry
