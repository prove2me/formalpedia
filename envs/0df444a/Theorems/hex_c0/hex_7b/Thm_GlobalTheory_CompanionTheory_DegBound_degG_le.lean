-- Prove2me | Theorems.hex_c0.hex_7b.Thm_GlobalTheory_CompanionTheory_DegBound_degG_le
-- name    : GlobalTheory.CompanionTheory.DegBound.degG_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:17.441873+00:00
-- url     : https://prove2.me/theorems/c07bd45c-b067-5f35-8451-548c526576c9
-- title:
--   Deg Bound: deg G le
-- statement:
--   The Deg Bound construction uses the deg G le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L174-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L174-L211

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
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
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.DegBound.degG_le (hF : MulF) (hI : MulI) (hW : WedgeI) (hS : SzFin) (hFS : FinSupp) (x : GA E n)
    (M : Matrix (Fin n) (Fin k) E) (s : Fin k → Fin n) (hs : M.submatrix s id = 1) (hk : k ≤ n) :
    degG x M ≤ n * (Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) * n) + logSizeM x.val) := by sorry
