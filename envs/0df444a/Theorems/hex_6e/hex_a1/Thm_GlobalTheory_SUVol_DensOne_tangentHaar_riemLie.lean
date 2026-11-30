-- Prove2me | Theorems.hex_6e.hex_a1.Thm_GlobalTheory_SUVol_DensOne_tangentHaar_riemLie
-- name    : GlobalTheory.SUVol.DensOne.tangentHaar_riemLie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:43:52.013941+00:00
-- url     : https://prove2.me/theorems/6ea194bb-796e-5917-a0e1-b10c9ef5efc7
-- title:
--   Dens One: tangent Haar riem Lie
-- statement:
--   The Dens One construction uses the tangent Haar riem Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L324-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L324-L364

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

theorem GlobalTheory.SUVol.DensOne.tangentHaar_riemLie [NumberField E] [NumberField.IsCMField E] (hG : G.det ≠ 0) (x : Frame Ψ r)
    (hx : ∀ τ, (mat x τ).det ≠ 0) [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)] :
    (tangentHaar (realSU Ψ G) (riemLie Ψ G x)).IsHaarMeasure ∧
      HasDensityOne (realSU Ψ G) (tangentHaar (realSU Ψ G) (riemLie Ψ G x)) (riemLie Ψ G x) := by sorry
