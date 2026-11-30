-- Prove2me | Theorems.hex_9b.hex_0e.Thm_GlobalTheory_CompanionTheory_TwFil_acrisZero_map_dividedXi
-- name    : GlobalTheory.CompanionTheory.TwFil.acrisZero_map_dividedXi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:49:21.570133+00:00
-- url     : https://prove2.me/theorems/9b0e745c-283b-5a82-ae5c-7c1388426e83
-- title:
--   Tw Fil: acris Zero map divided Xi
-- statement:
--   The Tw Fil construction uses the acris Zero map divided Xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L52-L58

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

theorem GlobalTheory.CompanionTheory.TwFil.acrisZero_map_dividedXi {A B : PAlg l} {f : A.A →+* B.A} (h : PdOk f) {c : B.W}
    (hc : WittVector.map f A.xi = c * B.xi) (k : ℕ) :
    h.acr0 (A.dxi0 k) = algebraMap B.W B.Acr0 c ^ k * B.dxi0 k := by sorry
