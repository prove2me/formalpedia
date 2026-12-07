-- Prove2me | Theorems.hex_b4.hex_fb.Thm_UpperTheory_exists_isPullback_geomFiber_baseChange_tower
-- name    : UpperTheory.exists_isPullback_geomFiber_baseChange_tower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:53:30.946072+00:00
-- url     : https://prove2.me/theorems/b4fb55fc-6b30-559c-97f7-859a627eedd0
-- title:
--   Upper Theory: exists is Pullback geom Fiber base Change tower
-- statement:
--   The Upper Theory construction uses the exists is Pullback geom Fiber base Change tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SimultaneousEigenspaces/ExistsIsPullbackGeomFiberBaseChangeTower.lean#L54-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SimultaneousEigenspaces/ExistsIsPullbackGeomFiberBaseChangeTower.lean#L54-L100

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_63.hex_d1.Def_Development_AutomorphicArithmetic_SimultaneousEigenspaces_ExistsIsPullbackGeomFiberBaseChangeTower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV UpperTheory.Gal.Int.Geo TensorProduct

theorem UpperTheory.exists_isPullback_geomFiber_baseChange_tower :
    ∀ (k K Ω Ω' : Type) [Field k] [Field K] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra K Ω'] (τ : k →+* K) (j : Ω →+* Ω'), (∀ x, j (algebraMap k Ω x) = algebraMap K Ω' (τ x)) → ∀ (H : HTower k), ∃ (u : (bcAlong H τ).geomZ Ω' ⟶ H.geomZ Ω) (v : ∀ g : H.Γ, GlobalTheory.Et.geom Ω' ((bcAlong H τ).s g ≫ (bcAlong H τ).q) ⟶ GlobalTheory.Et.geom Ω (H.s g ≫ H.q)), IsPullback u (pullback.snd _ _) (pullback.snd _ _) (Spec.map (CommRingCat.ofHom j)) ∧ (∀ g, IsPullback (v g) ((bcAlong H τ).sΩ Ω' g) (H.sΩ Ω g) u ∧ v g ≫ H.tΩ Ω g = (bcAlong H τ).tΩ Ω' g ≫ u) ∧ ∀ (σ : Ω ≃ₐ[k] Ω) (σ' : Ω' ≃ₐ[K] Ω'), (∀ x, σ' (j x) = j (σ x)) → GlobalTheory.Et.galMap Ω' (bcAlong H τ).q σ' ≫ u = u ≫ GlobalTheory.Et.galMap Ω H.q σ := by sorry
