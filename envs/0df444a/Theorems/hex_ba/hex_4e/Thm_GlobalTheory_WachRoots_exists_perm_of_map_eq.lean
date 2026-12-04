-- Prove2me | Theorems.hex_ba.hex_4e.Thm_GlobalTheory_WachRoots_exists_perm_of_map_eq
-- name    : GlobalTheory.WachRoots.exists_perm_of_map_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:17:25.909948+00:00
-- url     : https://prove2.me/theorems/ba4e9f5f-d580-5b72-a0ca-a32fcba03687
-- title:
--   Wach Roots: exists perm of map eq
-- statement:
--   The Wach Roots construction uses the exists perm of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L150-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L150-L156

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace

theorem GlobalTheory.WachRoots.exists_perm_of_map_eq {ι α : Type} [Fintype ι] {a b : ι → α}
    (h : Finset.univ.val.map a = Finset.univ.val.map b) : ∃ s : Equiv.Perm ι, ∀ i, b (s i) = a i := by sorry
