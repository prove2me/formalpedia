-- Prove2me | Theorems.hex_50.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_eq_of_generators
-- name    : GlobalTheory.CompanionTheory.Ar.SecTheta.eq_of_generators
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:14:42.636152+00:00
-- url     : https://prove2.me/theorems/50539e3b-1a66-4113-a564-ce2ea4f306bc
-- title:
--   Sec Theta: eq of generators
-- statement:
--   The Sec Theta construction uses the eq of generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L47-L64

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {X Y : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.SecTheta.eq_of_generators {B : Scheme.{0}} (h : Y ⟶ B) {W : Y.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (r : Fin n → Γ(Y, W))
    (hs : Function.Surjective (MvPolynomial.eval₂Hom (h.appLE ⊤ W le_top).hom r))
    {y₁ y₂ : Sp ℂ ⟶ Y} (h₁ : ⊤ ≤ y₁ ⁻¹ᵁ W) (h₂ : ⊤ ≤ y₂ ⁻¹ᵁ W) (hb : y₁ ≫ h = y₂ ≫ h)
    (hr : ∀ j, valAt' y₁ W (r j) = valAt' y₂ W (r j)) : y₁ = y₂ := by sorry
