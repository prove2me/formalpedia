-- Prove2me | Theorems.hex_6e.hex_e5.Thm_GlobalTheory_ChainPts_AdaptedCoef_repr_map_of_basis
-- name    : GlobalTheory.ChainPts.AdaptedCoef.repr_map_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:16:21.257483+00:00
-- url     : https://prove2.me/theorems/6ee5bea7-77b0-5fbc-83cf-7b61cccfdea4
-- title:
--   Adapted Coef: repr map of basis
-- statement:
--   The Adapted Coef construction uses the repr map of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprMapOfBasis.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprMapOfBasis.lean#L16-L29

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_d9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprMapOfBasis
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.Twist (resM app_resM)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.AdaptedCoef

theorem GlobalTheory.ChainPts.AdaptedCoef.repr_map_of_basis {R M M₁ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M₁]
    [Module R M₁] {ι κ : Type} (B : Module.Basis ι R M) (B₁ : Module.Basis κ R M₁) (σ : κ → ι)
    (hσ : Function.Injective σ) (q : M →ₗ[R] M₁) (hq : ∀ k, q (B (σ k)) = B₁ k)
    (hz : ∀ j, j ∉ Set.range σ → q (B j) = 0) (u : M) (k : κ) :
    B₁.repr (q u) k = B.repr u (σ k) := by sorry
