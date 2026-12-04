-- Prove2me | Theorems.hex_d3.hex_e3.Thm_GlobalTheory_CompanionTheory_CTFin_CapComm_capR_capS_commute
-- name    : GlobalTheory.CompanionTheory.CTFin.CapComm.capR_capS_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:52.83193+00:00
-- url     : https://prove2.me/theorems/d3e38e29-d657-505f-8275-76bc80b931f9
-- title:
--   Cap Comm: cap R cap S commute
-- statement:
--   The Cap Comm construction uses the cap R cap S commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliOperatorsCommute.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliOperatorsCommute.lean#L33-L41

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapComm
open Formalism.REAL

theorem GlobalTheory.CompanionTheory.CTFin.CapComm.capR_capS_commute (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (τ : E →+* ℂ)
    (u v : ℂ) :
    Commute (capR r s τ u) (capR r s τ v) ∧ Commute (capR r s τ u) (capS r s τ v) ∧
      Commute (capS r s τ u) (capS r s τ v) := by sorry
