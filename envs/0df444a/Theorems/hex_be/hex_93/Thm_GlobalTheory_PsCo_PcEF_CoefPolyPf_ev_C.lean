-- Prove2me | Theorems.hex_be.hex_93.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_ev_C
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.ev_C
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:44:53.033087+00:00
-- url     : https://prove2.me/theorems/be93514f-095c-592f-8d57-4888f067cbe0
-- title:
--   Coef Poly Pf: ev C
-- statement:
--   The Coef Poly Pf construction uses the ev C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L53-L54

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

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.ev_C (k : Mat n) (a : ℂ) : ev k (MvPolynomial.C a) = a := by sorry
