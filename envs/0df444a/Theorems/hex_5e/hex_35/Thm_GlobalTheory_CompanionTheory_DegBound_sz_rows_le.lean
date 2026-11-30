-- Prove2me | Theorems.hex_5e.hex_35.Thm_GlobalTheory_CompanionTheory_DegBound_sz_rows_le
-- name    : GlobalTheory.CompanionTheory.DegBound.sz_rows_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:46:04.293878+00:00
-- url     : https://prove2.me/theorems/5e354861-3085-50dc-b204-d34b00e8b4b4
-- title:
--   Deg Bound: sz rows le
-- statement:
--   The Deg Bound construction uses the sz rows le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L82-L85

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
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

theorem GlobalTheory.CompanionTheory.DegBound.sz_rows_le {K : Type} [NormedField K] {n k : ℕ} (X : Matrix (Fin n) (Fin n) K) (s : Fin k → Fin n) :
    sz (X.submatrix s id) ≤ sz X := by sorry
