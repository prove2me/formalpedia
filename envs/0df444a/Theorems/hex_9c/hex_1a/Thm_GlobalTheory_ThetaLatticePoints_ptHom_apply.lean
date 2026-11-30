-- Prove2me | Theorems.hex_9c.hex_1a.Thm_GlobalTheory_ThetaLatticePoints_ptHom_apply
-- name    : GlobalTheory.ThetaLatticePoints.ptHom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:32:37.064701+00:00
-- url     : https://prove2.me/theorems/9c1a5403-04ed-5e66-97b0-36f52825a5b6
-- title:
--   Theta Lattice Points: pt Hom apply
-- statement:
--   The Theta Lattice Points construction uses the pt Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PtHomInjective.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PtHomInjective.lean#L20-L21

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasis
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PtHomInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ThetaLatticePoints

theorem GlobalTheory.ThetaLatticePoints.ptHom_apply (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (a d : ℕ)
    (z : Matrix (Fin d) (Fin a) D.host.E) : ptHom D cc δ a d z = pt D (tor0 D cc δ) δ z := by sorry
