-- Prove2me | Theorems.hex_cc.hex_5e.Thm_GlobalTheory_CompanionTheory_TwFil_twist_acrisZero_preserves_filtration
-- name    : GlobalTheory.CompanionTheory.TwFil.twist_acrisZero_preserves_filtration
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:23.353386+00:00
-- url     : https://prove2.me/theorems/cc5ed954-b6a2-5c9b-9203-677b4f87fbcb
-- title:
--   Tw Fil: twist acris Zero preserves filtration
-- statement:
--   The Tw Fil construction uses the twist acris Zero preserves filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L80-L83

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

theorem GlobalTheory.CompanionTheory.TwFil.twist_acrisZero_preserves_filtration (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (r : ℕ) :
    ∀ x ∈ (tw σ A).Fil0 r, (pdOk_twId σ A).acr0 x ∈ A.Fil0 r := by sorry
