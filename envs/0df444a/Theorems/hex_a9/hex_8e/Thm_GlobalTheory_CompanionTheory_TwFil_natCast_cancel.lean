-- Prove2me | Theorems.hex_a9.hex_8e.Thm_GlobalTheory_CompanionTheory_TwFil_natCast_cancel
-- name    : GlobalTheory.CompanionTheory.TwFil.natCast_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:24.524906+00:00
-- url     : https://prove2.me/theorems/a98e6e1c-ec89-50b7-829e-8dce364c01d7
-- title:
--   Tw Fil: nat Cast cancel
-- statement:
--   The Tw Fil construction uses the nat Cast cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L127-L129

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwFil
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.CompanionTheory.TwFil.natCast_cancel (A : PAlg l) {k : ℕ} (hk : k ≠ 0) {a b : A.Acr0}
    (h : (k : A.Acr0) * a = (k : A.Acr0) * b) : a = b := by sorry
