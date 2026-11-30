-- Prove2me | Theorems.hex_98.hex_33.Thm_GlobalTheory_CompanionTheory_DegBound_rows_mul_frame
-- name    : GlobalTheory.CompanionTheory.DegBound.rows_mul_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:46:02.330153+00:00
-- url     : https://prove2.me/theorems/98333f12-44c6-5cff-a77b-e33e496659bb
-- title:
--   Deg Bound: rows mul frame
-- statement:
--   The Deg Bound construction uses the rows mul frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L121-L132

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.CompanionTheory.DegBound.rows_mul_frame (x : GA E n) (M : Matrix (Fin n) (Fin k) E) (s : Fin k → Fin n)
    (hs : M.submatrix s id = 1) :
    x.val.submatrix s id * ((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))) = 1 := by sorry
