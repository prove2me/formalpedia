-- Prove2me | Theorems.hex_99.hex_a3.Thm_GlobalTheory_CompanionTheory_TiltCompl_norm_pFlat_lt_one
-- name    : GlobalTheory.CompanionTheory.TiltCompl.norm_pFlat_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:32.093466+00:00
-- url     : https://prove2.me/theorems/99a34405-8377-5e5b-b3de-bc923f3be1a7
-- title:
--   Tilt Compl: norm p Flat lt one
-- statement:
--   The Tilt Compl construction uses the norm p Flat lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRingAdicCompletePrimeRegular.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRingAdicCompletePrimeRegular.lean#L15-L17

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_5f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingAdicCompletePrimeRegular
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltCompl
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.TiltCompl.norm_pFlat_lt_one : ‖pFlat l‖ < 1 := by sorry
