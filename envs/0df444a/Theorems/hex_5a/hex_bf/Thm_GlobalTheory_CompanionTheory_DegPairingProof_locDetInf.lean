-- Prove2me | Theorems.hex_5a.hex_bf.Thm_GlobalTheory_CompanionTheory_DegPairingProof_locDetInf
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.locDetInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:55:54.108356+00:00
-- url     : https://prove2.me/theorems/5abfbbe4-225f-5864-9ebf-dcb944ee149b
-- title:
--   Deg Pairing Proof: loc Det Inf
-- statement:
--   The Deg Pairing Proof construction uses the loc Det Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L148-L157

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof

theorem GlobalTheory.CompanionTheory.DegPairingProof.locDetInf (hM : MulI) {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hg : g.det ≠ 0) :
    Real.log (‖g.det‖ ^ 2) ≤ n * (Real.posLog ((n : ℝ) * n) + Real.posLog (sz g ^ 2)) := by sorry
