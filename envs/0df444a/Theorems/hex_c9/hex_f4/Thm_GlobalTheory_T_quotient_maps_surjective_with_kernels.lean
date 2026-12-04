-- Prove2me | Theorems.hex_c9.hex_f4.Thm_GlobalTheory_T_quotient_maps_surjective_with_kernels
-- name    : GlobalTheory.T.quotient_maps_surjective_with_kernels
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:14.4947+00:00
-- url     : https://prove2.me/theorems/c9f4a028-9ffa-559f-be39-e208b9f5d3ed
-- title:
--   T: quotient maps surjective with kernels
-- statement:
--   The T construction uses the quotient maps surjective with kernels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientMapsSurjectiveWithKernelsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientMapsSurjectiveWithKernelsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_03.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapsSurjectiveWithKernels
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_a5.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapsSurjectiveWithKernelsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quotient_maps_surjective_with_kernels : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ), Function.Surjective (A.uToQ n) ∧ RingHom.ker (A.uToQ n) = Ideal.span {(l : A.U) ^ n} ∧ Function.Surjective (A.uToPQ n) ∧ (n ≠ 0 → RingHom.ker (A.uToPQ n) = Ideal.span {(l : A.U)}) := by sorry
