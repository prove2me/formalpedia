-- Prove2me | Theorems.hex_bd.hex_6d.Thm_GlobalTheory_CompanionTheory_Untilt_uToQ_surjective
-- name    : GlobalTheory.CompanionTheory.Untilt.uToQ_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:32:56.006799+00:00
-- url     : https://prove2.me/theorems/bd6d81df-fa29-58b1-a1e4-c35bd6eb5364
-- title:
--   Untilt: u To Q surjective
-- statement:
--   The Untilt construction uses the u To Q surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientMapsSurjectiveWithKernels.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientMapsSurjectiveWithKernels.lean#L28-L33

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_84.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFiltrationGeneratedByDividedXiStatement
import Definitions.hex_03.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapsSurjectiveWithKernels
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt

theorem GlobalTheory.CompanionTheory.Untilt.uToQ_surjective {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ) :
    Function.Surjective (A.uToQ n) := by sorry
