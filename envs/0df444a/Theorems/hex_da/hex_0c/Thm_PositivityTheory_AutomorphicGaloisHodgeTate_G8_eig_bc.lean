-- Prove2me | Theorems.hex_da.hex_0c.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_eig_bc
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.eig_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:54:03.963676+00:00
-- url     : https://prove2.me/theorems/da0c190a-0b0e-5b42-b6f8-10725ffb8295
-- title:
--   G8: eig bc
-- statement:
--   The G8 construction uses the eig bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/HOpCover.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/HOpCover.lean#L31-L45

import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector
import Definitions.hex_b8.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeMatrices_HodgeMat
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_37.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HOpCover
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.eig_bc (hBC : HodgeBC) {k k' : Type} [Field k] [Field k'] (φ : k →+* k') (H : HTower k) [IsProper H.q] (H' : HTower k')
    (ι' : H.Γ → H'.Γ) (bc : TowerBC φ H H' id ι') (h1 : ∀ g, IsFinite (H.s g)) (h2 : ∀ g, Etale (H.s g)) (θ' : H'.Γ → k')
    (a b : ℕ) (x : hodgeH H'.q a b) (hx0 : x ≠ 0) (hx : IsHEig H' θ' a b x) {I : Type} [Fintype I] [DecidableEq I]
    (c : Module.Basis I k (hodgeH H.q a b)) :
    ∃ y : I → k', y ≠ 0 ∧ ∀ g, (LinearMap.toMatrix c c (hOp H g (h1 g) (h2 g) a b)).map φ *ᵥ y = θ' (ι' g) • y := by sorry
