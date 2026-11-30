-- Prove2me | Theorems.hex_7d.hex_c6.Thm_GlobalTheory_CompanionTheory_BaseAcris_cris_natCast_pow
-- name    : GlobalTheory.CompanionTheory.BaseAcris.cris_natCast_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:09.452323+00:00
-- url     : https://prove2.me/theorems/7dc61a37-868d-5767-b09a-df11ea93db30
-- title:
--   Base Acris: cris nat Cast pow
-- statement:
--   The Base Acris construction uses the cris nat Cast pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingComparisonOfBase.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingComparisonOfBase.lean#L94-L95

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_75.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingComparisonOfBase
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseAcris
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem GlobalTheory.CompanionTheory.BaseAcris.cris_natCast_pow (n : ℕ) : A.cris n ((l : Acris l) ^ n) = 0 := by sorry
