-- Prove2me | Theorems.hex_b0.hex_cf.Thm_GlobalTheory_CompanionTheory_Degree_span_basisMat
-- name    : GlobalTheory.CompanionTheory.Degree.span_basisMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:56:09.134039+00:00
-- url     : https://prove2.me/theorems/b0cfa66c-3680-539f-a491-53fd5a6352d4
-- title:
--   Degree: span basis Mat
-- statement:
--   The Degree construction uses the span basis Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeRationalSubspace.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeRationalSubspace.lean#L24-L27

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Degree
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Degree.span_basisMat (W : Submodule E (Fin n → E)) :
    Submodule.span E (Set.range (basisMat W)ᵀ) = W := by sorry
