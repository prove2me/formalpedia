-- Prove2me | Theorems.hex_89.hex_86.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_polyAlg_poly
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.polyAlg_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:24.920421+00:00
-- url     : https://prove2.me/theorems/89869e91-400b-50ed-b235-aeb7f513b6c2
-- title:
--   Coef Poly Pf: poly Alg poly
-- statement:
--   The Coef Poly Pf construction uses the poly Alg poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L125-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L125-L147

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

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.polyAlg_poly {φ : C(KG ε, ℂ)} (hφ : φ ∈ polyAlg ε) : ∃ P : Poly n, ∀ h, φ h = ev (toMK h) P := by sorry
