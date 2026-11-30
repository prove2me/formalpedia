-- Prove2me | Theorems.hex_88.hex_e2.Thm_P2M_GlobalTheory_GLq_GalSer_phi_pow__6e2f8625d4df
-- name    : P2M_GlobalTheory_GLq_GalSer_phi_pow__6e2f8625d4df
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:00.059818+00:00
-- url     : https://prove2.me/theorems/88e21cdb-67f4-4035-bc9c-97b6f701d9fc
-- title:
--   P2 M Global Theory GLq Gal Ser phi pow  6e2f8625d4df: P2 M Global Theory GLq Gal Ser phi pow  6e2f8625d4df
-- statement:
--   The P2 M Global Theory GLq Gal Ser phi pow  6e2f8625d4df construction uses the P2 M Global Theory GLq Gal Ser phi pow  6e2f8625d4df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L88-L89

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]

theorem P2M_GlobalTheory_GLq_GalSer_phi_pow__6e2f8625d4df (L : LabelDatum g) (τ : ℂ ≃+* ℂ) (x : Fbar g) (n : ℕ) : phi L τ (x ^ n) = phi L τ x ^ n := by sorry

alias «GlobalTheory».«GLq».«GalSer».«phi_pow'» := P2M_GlobalTheory_GLq_GalSer_phi_pow__6e2f8625d4df
