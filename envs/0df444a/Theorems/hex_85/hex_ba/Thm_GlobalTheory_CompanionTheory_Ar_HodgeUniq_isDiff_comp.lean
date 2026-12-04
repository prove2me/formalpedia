-- Prove2me | Theorems.hex_85.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUniq_isDiff_comp
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeUniq.isDiff_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:23:39.357718+00:00
-- url     : https://prove2.me/theorems/85ba7311-97b9-576d-a765-17d51a867d56
-- title:
--   Hodge Uniq: is Diff comp
-- statement:
--   The Hodge Uniq construction uses the is Diff comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolUnifCompareIsogeny.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolUnifCompareIsogeny.lean#L18-L28

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertDataEqOfLbIsoPowPull
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_a3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogeny
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeUniq
open GlobalTheory.CompanionTheory.Ar.Flat.PerGram
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A']

theorem GlobalTheory.CompanionTheory.Ar.HodgeUniq.isDiff_comp {M : LB A.left} {M' : LB A'.left} {g g' : ℕ} (u : HolUnif A M g) (u' : HolUnif A' M' g')
    (d₂ : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) (f : A' ⟶ A) (F : (Fin g' → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (hF : ∀ z, u.ex (F z) = u'.ex z ≫ f) {a' : Fin g' → ℂ} {x' : epsR ℂ ⟶ A'} (ht : IsTangent x')
    (hd : u'.IsDiff a' x') : u.IsDiff (F a') (x' ≫ f) := by sorry
