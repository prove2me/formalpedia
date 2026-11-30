-- Prove2me | Theorems.hex_b4.hex_af.Thm_GlobalTheory_SUVol_DensOne_tangentHaar_realSU_of_map
-- name    : GlobalTheory.SUVol.DensOne.tangentHaar_realSU_of_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:31:40.063136+00:00
-- url     : https://prove2.me/theorems/b4af3fb0-98a6-5a89-851e-e2e7e840fddb
-- title:
--   Dens One: tangent Haar real SU of map
-- statement:
--   The Dens One construction uses the tangent Haar real SU of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L304-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L304-L322

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)

theorem GlobalTheory.SUVol.DensOne.tangentHaar_realSU_of_map [NumberField E] [NumberField.IsCMField E] (hG : G.det ≠ 0)
    [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (Φ : V →ₗ[ℝ] (Ψ → Fin r → Fin r → ℂ))
    (hinj : Function.Injective Φ) (hrange : ∀ X, X ∈ realLie Ψ G ↔ ∃ v, Φ v = X) :
    (tangentHaar (realSU Ψ G) (μ.map Φ)).IsHaarMeasure ∧
      HasDensityOne (realSU Ψ G) (tangentHaar (realSU Ψ G) (μ.map Φ)) (μ.map Φ) := by sorry
