-- Prove2me | Theorems.hex_73.hex_ab.Thm_GlobalTheory_CompanionTheory_ChamberInd_finite_nrm
-- name    : GlobalTheory.CompanionTheory.ChamberInd.finite_nrm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:49.339159+00:00
-- url     : https://prove2.me/theorems/73abae0f-3098-52fb-95a0-d9bd6d70402b
-- title:
--   Chamber Ind: finite nrm
-- statement:
--   The Chamber Ind construction uses the finite nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryChamberDecomposition.lean#L88-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryChamberDecomposition.lean#L88-L100

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_fe.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryChamberDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChamberInd
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.ChamberInd.finite_nrm (α : Fin m → ℂˣ) (T : Set (Fin m → ℂˣ)) (hT : ∀ β ∈ T, GlobalTheory.LGrp.WeylConjU α β) :
    (nrm '' T).Finite := by sorry
