-- Prove2me | Theorems.hex_73.hex_d6.Thm_GlobalTheory_KeyKa_KosKer_mulVec_empty
-- name    : GlobalTheory.KeyKa.KosKer.mulVec_empty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:54:48.003644+00:00
-- url     : https://prove2.me/theorems/73d6972e-7cf4-4e66-b29b-dafd598e257c
-- title:
--   Kos Ker: mul Vec empty
-- statement:
--   The Kos Ker construction uses the mul Vec empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MulVecCongrDeg.lean#L36-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MulVecCongrDeg.lean#L36-L51

import Mathlib
import Definitions.hex_cd.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_DegProd
import Definitions.hex_46.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MulVecCongrDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KosKer
open Matrix
variable {g d : ℕ} {N : ℕ → ℕ}

theorem GlobalTheory.KeyKa.KosKer.mulVec_empty {R : Type} [CommRing R] (m : Fin g → ∀ j j', Matrix (Fin (N j)) (Fin (N j')) R)
    (ev : ∀ j, Matrix (Fin d) (Fin (N j)) R) (u : KIx g d N → R) (a : Fin (N 0)) :
    (kosD m ev *ᵥ u) (.inl ⟨∅, a⟩) = (∑ i, m i 0 1 *ᵥ (fun k => u (.inl ⟨{i}, k⟩))) a := by sorry
