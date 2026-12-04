-- Prove2me | Theorems.hex_63.hex_af.Thm_GlobalTheory_CompanionTheory_TorNorm_logSizeM_tor
-- name    : GlobalTheory.CompanionTheory.TorNorm.logSizeM_tor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:28.18394+00:00
-- url     : https://prove2.me/theorems/63af4ccc-e3e0-5598-9f78-bcd671a39398
-- title:
--   Tor Norm: log Size M tor
-- statement:
--   The Tor Norm construction uses the log Size M tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCVPosIdele.lean#L48-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCVPosIdele.lean#L48-L81

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_6c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCVPosIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorNorm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.TorNorm.logSizeM_tor {n : ℕ} (x : Fin n → ℝ) :
    logSizeM (An.tor E x : GA E n).val ≤ Module.finrank ℚ E * ‖x‖ := by sorry
