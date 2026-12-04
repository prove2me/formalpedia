-- Prove2me | Theorems.hex_bc.hex_b8.Thm_GlobalTheory_CompanionTheory_CTFin_CapComm_qdet_commute_self
-- name    : GlobalTheory.CompanionTheory.CTFin.CapComm.qdet_commute_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:11:01.068154+00:00
-- url     : https://prove2.me/theorems/bcb80c51-fcf2-5ec5-9bfb-dc022cf4cd77
-- title:
--   Cap Comm: qdet commute self
-- statement:
--   The Cap Comm construction uses the qdet commute self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliOperatorsCommute.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliOperatorsCommute.lean#L29-L31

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

theorem GlobalTheory.CompanionTheory.CTFin.CapComm.qdet_commute_self {A : Type} [Ring A] [Algebra ℂ A] {k : ℕ} {X : Fin k → Fin k → A}
    (hX : GlRel X) (u v : ℂ) : Commute (qdet X u) (qdet X v) := by sorry
