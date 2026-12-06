-- Prove2me | Theorems.hex_54.hex_1f.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_CoverOfPf_toMatrix_map
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.CoverOfPf.toMatrix_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:02:45.210312+00:00
-- url     : https://prove2.me/theorems/541faddd-1fc5-51a0-aa38-4a5878a5519f
-- title:
--   Cover Of Pf: to Matrix map
-- statement:
--   The Cover Of Pf construction uses the to Matrix map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CoverOfPf.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CoverOfPf.lean#L47-L54

import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GaloisActionWeightSpectralE1Apply
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_0c.hex_4a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOfPf
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8 PositivityTheory.AutomorphicGaloisHodgeTate.G8.CoverOfPf

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.CoverOfPf.toMatrix_map {R : Type*} [CommSemiring R] {M M' N N' : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : Module.Basis ι R M)
    (b' : Module.Basis κ R N) (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N') (φ : M' →ₗ[R] N') :
    LinearMap.toMatrix (b.map e) (b'.map e') φ =
      LinearMap.toMatrix b b' (e'.symm.toLinearMap ∘ₗ φ ∘ₗ e.toLinearMap) := by sorry
