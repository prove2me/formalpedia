-- Prove2me | Theorems.hex_d8.hex_ec.Thm_GlobalTheory_CompanionTheory_InvStep_scale_cell
-- name    : GlobalTheory.CompanionTheory.InvStep.scale_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:12:27.829673+00:00
-- url     : https://prove2.me/theorems/d8ecdbc1-4048-5c57-a38a-988f1b165b84
-- title:
--   Inv Step: scale cell
-- statement:
--   The Inv Step construction uses the scale cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryInverseReduction.lean#L143-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryInverseReduction.lean#L143-L161

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_14.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShellMeasure
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylCellUnitaryGroupLongSimpleReflectionIffStatement
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpelStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqRankOneFactorSL2OfGeometricOnShellsStatement
import Definitions.hex_97.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryBorelEqDiagonalMulUnipotentStatement
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiDeltaUConjLongSimpleReflectionUnitaryStatement
import Definitions.hex_2e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRankOneSphericalIntegrandDiagonalTorusFacStatement
import Definitions.hex_da.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellHaarRightTranslateInvariantStatement
import Definitions.hex_a3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCellStatement
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValueStatement
import Definitions.hex_dc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDepthPowerLastSimpleReflectionCellStatement
import Definitions.hex_ad.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylSimpleReflectionRevCommSqEqOneStatement
import Definitions.hex_75.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningLastEven
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryInverseReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvStep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}

theorem GlobalTheory.CompanionTheory.InvStep.scale_cell (h : IsUnramInv ϖ σ q) (k : Fin (n / 2)) (hk : ¬ k.val + 1 < n / 2) (y : GU σ n)
    (hyK : y ∈ KU σ n) (hy : IsWeylRep (simpleU k) (y : GL (Fin n) L)) [MeasurableSpace (cellU y)]
    [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure] (hμ : μ ((KU σ n).subgroupOf (cellU y)) = 1)
    (α : Fin (n / 2) → ℂˣ) (t : GU σ n)
    (ht : ∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) :
    ∃ s : ℂ, (∀ F : GU σ n → ℂ, ∫ u : cellU y, F (t⁻¹ * u * t) ∂μ = s * ∫ u : cellU y, F u ∂μ) ∧
      chiDeltaU q (fun i => (α i : ℂ)) (y⁻¹ * t * y) * s = chiDeltaU q (fun i => (actU k α i : ℂ)) t := by sorry
