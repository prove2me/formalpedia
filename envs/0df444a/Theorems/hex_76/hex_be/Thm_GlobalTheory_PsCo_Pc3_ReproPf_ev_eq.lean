-- Prove2me | Theorems.hex_76.hex_be.Thm_GlobalTheory_PsCo_Pc3_ReproPf_ev_eq
-- name    : GlobalTheory.PsCo.Pc3.ReproPf.ev_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:14.961607+00:00
-- url     : https://prove2.me/theorems/76be0bb8-ff66-567b-9df8-9790da8f89d1
-- title:
--   Repro Pf: ev eq
-- statement:
--   The Repro Pf construction uses the ev eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReproducingPolynomialValueAtOneMaxCompact.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReproducingPolynomialValueAtOneMaxCompact.lean#L17-L17

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.ReproPf
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.PsCo.Pc3.ReproPf.ev_eq (k : KG ε) (P : Poly n) : ev (toMK k) P = eval (pt ε k) P := by sorry
