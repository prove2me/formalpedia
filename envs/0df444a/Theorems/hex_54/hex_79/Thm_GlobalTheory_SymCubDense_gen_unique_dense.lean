-- Prove2me | Theorems.hex_54.hex_79.Thm_GlobalTheory_SymCubDense_gen_unique_dense
-- name    : GlobalTheory.SymCubDense.gen_unique_dense
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:16:41.559442+00:00
-- url     : https://prove2.me/theorems/5479ccf6-233b-5157-8946-cd30dea21d82
-- title:
--   Sym Cub Dense: gen unique dense
-- statement:
--   The Sym Cub Dense construction uses the gen unique dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetryCubicalBundleOfDenseAbelianNormalBase.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetryCubicalBundleOfDenseAbelianNormalBase.lean#L16-L29

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCubicalRigidifiedExtension
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetryCubicalBundleOfDenseAbelianNormalBase
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymCubDense
open GlobalTheory.UU

theorem GlobalTheory.SymCubDense.gen_unique_dense {S U X Y : Scheme.{0}} [IsLocallyNoetherian S] (hS : Geo.Tor.IsNormalScheme S)
    (j : U ⟶ S) [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] (T : Over S) [Smooth T.hom]
    {F : Y ⟶ T.left} {p : Y ⟶ U} (hP : IsPullback F p T.hom j) (e : U ⟶ Y) (he : e ≫ p = 𝟙 _)
    (hp : Function.Surjective p.appTop.hom) {M : LB X} (hM : M.IsLB) {K K' : Type} [Fintype K] [Fintype K']
    {φ : K → (T.left ⟶ X)} {ε : K → ℤ} {φ' : K' → (T.left ⟶ X)} {ε' : K' → ℤ} (hF : FormEq φ' ε' φ ε)
    {u : LB.Gen (LB.LinComb M φ ε)} {u' : LB.Gen (LB.LinComb M φ' ε')} (hu : u.IsGen) (hu' : u'.IsGen)
    (h : ∀ y J, Good M y J → val u (e ≫ F) y J = val u' (e ≫ F) y J)
    (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) (J) (hJ : Good M z J) : val u r z J = val u' r z J := by sorry
