-- Prove2me | Theorems.hex_5a.hex_bd.Thm_GlobalTheory_BadPt_exists_form_of_mem_dualSubmodule
-- name    : GlobalTheory.BadPt.exists_form_of_mem_dualSubmodule
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:45:32.615631+00:00
-- url     : https://prove2.me/theorems/5abd8c01-1e11-5f0a-9e91-b8c6cfcb145e
-- title:
--   Bad Pt: exists form of mem dual Submodule
-- statement:
--   The Bad Pt construction uses the exists form of mem dual Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionLagrangianSign.lean#L43-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionLagrangianSign.lean#L43-L60

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSign
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt

theorem GlobalTheory.BadPt.exists_form_of_mem_dualSubmodule {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {H W W' W₀ : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
    [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] [AddCommGroup W₀] [Module R W₀]
    (a : W →ₗ[K] H) (k : W →ₗ[K] W') (hk : Function.Bijective k) (t : W₀ →ₛₗ[algebraMap R K] W')
    (B : LinearMap.BilinForm K H) (N : Submodule R H) (hN : ∀ x x₀, k x = t x₀ → a x ∈ N) {s : H}
    (hs : s ∈ B.dualSubmodule N) :
    ∃ l : W₀ →ₗ[R] R, ∀ x x₀, k x = t x₀ → B s (a x) = algebraMap R K (l x₀) := by sorry
