-- Prove2me | Theorems.hex_9a.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_htDual_eq_eigLat
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeChar0.htDual_eq_eigLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:13:03.223799+00:00
-- url     : https://prove2.me/theorems/9a0233bd-9788-5447-8218-9d2288cf4673
-- title:
--   Hodge Char0: ht Dual eq eig Lat
-- statement:
--   The Hodge Char0 construction uses the ht Dual eq eig Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptAwayFromPrimes.lean#L221-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptAwayFromPrimes.lean#L221-L226

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable (M : LieModel G ξ E) {L : LB G.left} {n : ℕ} {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E)
  (σ : O →+* Ω) {q : Cpt ξ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeChar0.htDual_eq_eigLat (hL : L.IsLB) (hn : unitAt ξ q (n : Ω))
    (hbi : ∀ x, (∀ w ∈ M.omLat q, w x ∈ regAt ξ q) → x ∈ M.lat q) :
    M.htDual L n ρ σ q = M.eigLat ρ σ q := by sorry
