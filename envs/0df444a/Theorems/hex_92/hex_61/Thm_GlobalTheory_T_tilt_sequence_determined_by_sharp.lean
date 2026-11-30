-- Prove2me | Theorems.hex_92.hex_61.Thm_GlobalTheory_T_tilt_sequence_determined_by_sharp
-- name    : GlobalTheory.T.tilt_sequence_determined_by_sharp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:10.973488+00:00
-- url     : https://prove2.me/theorems/926184c4-bcaf-5c10-8990-3d517a469bcd
-- title:
--   T: tilt sequence determined by sharp
-- statement:
--   The T construction uses the tilt sequence determined by sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TiltSequenceDeterminedBySharpStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TiltSequenceDeterminedBySharpStatement.lean#L8-L9

import Mathlib
import Definitions.hex_93.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TiltSequenceDeterminedBySharp
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_5e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TiltSequenceDeterminedBySharpStatement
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

theorem GlobalTheory.T.tilt_sequence_determined_by_sharp : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (a b : ℕ → A.A), (∀ i, a (i + 1) ^ l = a i) → (∀ i, b (i + 1) ^ l = b i) → (∀ i, A.sharp (a i) = A.sharp (b i)) → a = b := by sorry
