-- Prove2me | Theorems.hex_87.hex_ce.Thm_GlobalTheory_ZJ_CubeGen_exists_gen_cube
-- name    : GlobalTheory.ZJ.CubeGen.exists_gen_cube
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:09:03.209958+00:00
-- url     : https://prove2.me/theorems/87ce7b58-5aa7-4a20-8838-9c6b7fa560cb
-- title:
--   Cube Gen: exists gen cube
-- statement:
--   The Cube Gen construction uses the exists gen cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFacOfClosedPoint.lean#L197-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFacOfClosedPoint.lean#L197-L240

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G' : Over S'} [GrpObj G']

theorem GlobalTheory.ZJ.CubeGen.exists_gen_cube (L : RigLB G) (cub : CubicalStr G L) (θ : LB.Sec L.L) {T : Over S} (x b c : T ⟶ G)
    (h : ∀ i y, (six x b c i).left y ∈ Out.nonzeroLocus θ) :
    ∃ g : LB.Gen (L.L.pull x.left), g.IsGen ∧ ∀ ν : Nrm L.L, IsNrm L.L ν → ∀ (p : ℕ) [Fact p.Prime]
      (q : Sp (PadicAlgCl p) ⟶ T.left) (δ : ℝ), 0 < δ → NormOne ν L.rig (q ≫ T.hom) →
      NormOne (φ := thφ G (x3 G)) (ε := thε) ν cub.t (q ≫ (lift x (lift b c)).left) →
      (∀ i j, Set.range (q ≫ (six x b c i).left) ⊆ L.L.U j →
        ‖valF (q ≫ (six x b c i).left) _ (θ.f j)‖ * ν p (q ≫ (six x b c i).left) j = δ) → NormOne ν g q := by sorry
