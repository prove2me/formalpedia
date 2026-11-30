-- Prove2me | Theorems.hex_8c.hex_b0.Thm_GlobalTheory_ZH_DualSection_mul_dotProduct_mem_of_mem_span
-- name    : GlobalTheory.ZH.DualSection.mul_dotProduct_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:24:59.146198+00:00
-- url     : https://prove2.me/theorems/8cb096cf-c208-5720-b91f-c56a6c0572c3
-- title:
--   Dual Section: mul dot Product mem of mem span
-- statement:
--   The Dual Section construction uses the mul dot Product mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSumDivThetaConstDotProductMem.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSumDivThetaConstDotProductMem.lean#L29-L39

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FfDivFfMemOfSpecializes
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_c4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMem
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualSection

theorem GlobalTheory.ZH.DualSection.mul_dotProduct_mem_of_mem_span {o Ω J : Type} [CommRing o] [Field Ω] [Algebra o Ω] [Fintype J]
    (O : Subalgebra o Ω) (a : Ω) (u : J → Ω) (V : Set (J → Ω)) (hV : ∀ v ∈ V, a * (u ⬝ᵥ v) ∈ O) :
    ∀ v ∈ Submodule.span O V, a * (u ⬝ᵥ v) ∈ O := by sorry
