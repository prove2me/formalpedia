-- Prove2me | Theorems.hex_49.hex_a2.Thm_GlobalTheory_TopInv_atNL_int
-- name    : GlobalTheory.TopInv.atNL_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:22.190278+00:00
-- url     : https://prove2.me/theorems/49a2ed68-6db8-5b3f-a2df-d3a5951b35d8
-- title:
--   Top Inv: at NL int
-- statement:
--   The Top Inv construction uses the at NL int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L283-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L283-L288

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem GlobalTheory.TopInv.atNL_int {N : ℕ} (i : ℕ) (w : Sp E N) (c : E) (h : ∀ l, IntAt P (w l / c)) : IntAt P (atNL E N i w / c) := by sorry
