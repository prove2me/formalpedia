-- Prove2me | Theorems.hex_71.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_Degree_ker_toLin__eq_bot_721621c22183
-- name    : P2M_GlobalTheory_CompanionTheory_Degree_ker_toLin__eq_bot_721621c22183
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:46.63939+00:00
-- url     : https://prove2.me/theorems/7180b640-be3b-5011-9603-daf66b75f54f
-- title:
--   P2 M Global Theory Companion Theory Degree ker to Lin  eq bot 721621c22183: P2 M Global Theory Companion Theory Degree ker to Lin  eq bot 721621c22183
-- statement:
--   The P2 M Global Theory Companion Theory Degree ker to Lin  eq bot 721621c22183 construction uses the P2 M Global Theory Companion Theory Degree ker to Lin  eq bot 721621c22183 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeRationalSubspace.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeRationalSubspace.lean#L34-L37

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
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

theorem P2M_GlobalTheory_CompanionTheory_Degree_ker_toLin__eq_bot_721621c22183 (g : GL (Fin n) E) : LinearMap.ker (Matrix.toLin' g.val) = ⊥ := by sorry

alias «GlobalTheory».«CompanionTheory».«Degree».«ker_toLin'_eq_bot» := P2M_GlobalTheory_CompanionTheory_Degree_ker_toLin__eq_bot_721621c22183
