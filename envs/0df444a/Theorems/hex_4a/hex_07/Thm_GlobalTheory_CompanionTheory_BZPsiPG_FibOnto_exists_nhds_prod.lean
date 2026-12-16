-- Prove2me | Theorems.hex_4a.hex_07.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibOnto_exists_nhds_prod
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.FibOnto.exists_nhds_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:09.474267+00:00
-- url     : https://prove2.me/theorems/4a079d09-4c9f-53c2-88b0-53e75d1b0940
-- title:
--   Fib Onto: exists nhds prod
-- statement:
--   The Fib Onto construction uses the exists nhds prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothRightInv.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothRightInv.lean#L54-L60

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_da.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralIntertwinesUnipotentStatement
import Definitions.hex_ba.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UMLeviMulUMLevi
import Definitions.hex_fe.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedGeneratedByKFiniteStatement
import Definitions.hex_f8.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormalOpenSubgroupCompactStatement
import Definitions.hex_c6.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteImageCompactRightInvariantStatement
import Definitions.hex_4c.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreSubgroupOpenCompactStatement
import Definitions.hex_d6.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTensorFixedParabolicNearOneStatement
import Definitions.hex_5a.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralSupportSubgroupStatement
import Definitions.hex_a5.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralVanishingSubgroupStatement
import Definitions.hex_e8.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralVanishingOpenSubgroupStatement
import Definitions.hex_52.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRightInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibOnto
open Topology GlobalTheory.SplitWeil

theorem GlobalTheory.CompanionTheory.BZPsiPG.FibOnto.exists_nhds_prod {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (F : X → Y → Z) (hF : Continuous fun p : X × Y => F p.1 p.2) (x : X) (y : Y) {U : Set Z} (hU : U ∈ 𝓝 (F x y)) :
    ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 y, ∀ a ∈ A, ∀ b ∈ B, F a b ∈ U := by sorry
