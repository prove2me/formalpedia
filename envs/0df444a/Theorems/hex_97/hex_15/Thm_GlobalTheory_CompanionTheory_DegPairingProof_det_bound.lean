-- Prove2me | Theorems.hex_97.hex_15.Thm_GlobalTheory_CompanionTheory_DegPairingProof_det_bound
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.det_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:55:27.932324+00:00
-- url     : https://prove2.me/theorems/97150437-f0aa-55b3-b77d-f477d0093838
-- title:
--   Deg Pairing Proof: det bound
-- statement:
--   The Deg Pairing Proof construction uses the det bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L336-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L336-L363

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.DegPairingProof.det_bound (hF : MulF) (hI : MulI) (hSz : SzFin) (hL : LogAbsBasic) (hC : ConjPlaces) (g : GA E n) :
    logAbs g.val.det ≤ n * (Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) * n) + logSizeM g.val) := by sorry
