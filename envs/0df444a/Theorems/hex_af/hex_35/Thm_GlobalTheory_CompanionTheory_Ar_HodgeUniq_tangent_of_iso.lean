-- Prove2me | Theorems.hex_af.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUniq_tangent_of_iso
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeUniq.tangent_of_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:55:11.862249+00:00
-- url     : https://prove2.me/theorems/af35be70-4de1-50a8-9b79-c9e5f79270b9
-- title:
--   Hodge Uniq: tangent of iso
-- statement:
--   The Hodge Uniq construction uses the tangent of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolUnifCompareIsogeny.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolUnifCompareIsogeny.lean#L30-L36

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertDataEqOfLbIsoPowPull
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_a3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogeny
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

theorem GlobalTheory.CompanionTheory.Ar.HodgeUniq.tangent_of_iso (e : A' ≅ A) [IsMonHom e.hom] {x : epsR ℂ ⟶ A} {x' : epsR ℂ ⟶ A'} (hx : IsTangent x)
    (h : x' ≫ e.hom = x) : IsTangent x' := by sorry
