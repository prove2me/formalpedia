-- Prove2me | Theorems.hex_68.hex_fb.Thm_GlobalTheory_SphereMassProof_dx_shell
-- name    : GlobalTheory.SphereMassProof.dx_shell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:06:25.161892+00:00
-- url     : https://prove2.me/theorems/68fb0dd6-b394-54b1-b5d7-735bf7824f06
-- title:
--   Sphere Mass Proof: dx shell
-- statement:
--   The Sphere Mass Proof construction uses the dx shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PositiveDefiniteUnitSphereMassProof.lean#L70-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PositiveDefiniteUnitSphereMassProof.lean#L70-L91

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.SphereMassProof

theorem GlobalTheory.SphereMassProof.dx_shell {M : ℕ} {fib : ℝ → Measure (Sp M 0)} (h : IsDxDq fib) (a b : ℝ) (ha : 0 ≤ a) :
    dx M 0 (qf ⁻¹' Set.Ioc a b) = ∫⁻ t in Set.Ioc a b, fib t Set.univ := by sorry
