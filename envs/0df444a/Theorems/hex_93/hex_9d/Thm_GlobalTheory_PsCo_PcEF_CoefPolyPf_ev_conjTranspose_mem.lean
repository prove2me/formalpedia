-- Prove2me | Theorems.hex_93.hex_9d.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_ev_conjTranspose_mem
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.ev_conjTranspose_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:31.987024+00:00
-- url     : https://prove2.me/theorems/939dabce-b391-5e16-acf8-46563e10444a
-- title:
--   Coef Poly Pf: ev conj Transpose mem
-- statement:
--   The Coef Poly Pf construction uses the ev conj Transpose mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L59-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L59-L88

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.ev_conjTranspose_mem (P : Poly n) :
    (fun (k : Mat n) (h : KG ε) => ev (kᴴ * toMK h) P) ∈ Submodule.span ℂ (Gen (ε := ε)) := by sorry
