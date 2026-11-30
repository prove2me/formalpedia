-- Prove2me | Theorems.hex_c5.hex_4a.Thm_GlobalTheory_CompanionTheory_SatPow_isPermW_one
-- name    : GlobalTheory.CompanionTheory.SatPow.isPermW_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:19:42.219541+00:00
-- url     : https://prove2.me/theorems/c54a710e-9e48-5f33-ae53-cc91d6f766f8
-- title:
--   Sat Pow: is Perm W one
-- statement:
--   The Sat Pow construction uses the is Perm W one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsPermWOne.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsPermWOne.lean#L16-L17

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow
variable {L : Type} [Field L] {σ : L →+* L} {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatPow.isPermW_one : IsPermW (1 : GU σ n) 1 := by sorry
