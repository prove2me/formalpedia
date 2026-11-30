-- Prove2me | Theorems.hex_78.hex_46.Thm_GlobalTheory_CompanionTheory_ChamberInd_weylConj_swap
-- name    : GlobalTheory.CompanionTheory.ChamberInd.weylConj_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:51.174956+00:00
-- url     : https://prove2.me/theorems/78461cfb-a75a-56f7-ac0a-a5d1407cca55
-- title:
--   Chamber Ind: weyl Conj swap
-- statement:
--   The Chamber Ind construction uses the weyl Conj swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryChamberDecomposition.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryChamberDecomposition.lean#L68-L71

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

theorem GlobalTheory.CompanionTheory.ChamberInd.weylConj_swap {α χ : Fin m → ℂˣ} (h : GlobalTheory.LGrp.WeylConjU α χ) (i j : Fin m) :
    GlobalTheory.LGrp.WeylConjU α (χ ∘ Equiv.swap i j) := by sorry
