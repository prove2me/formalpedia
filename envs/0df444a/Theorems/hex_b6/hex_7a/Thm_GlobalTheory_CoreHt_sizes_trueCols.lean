-- Prove2me | Theorems.hex_b6.hex_7a.Thm_GlobalTheory_CoreHt_sizes_trueCols
-- name    : GlobalTheory.CoreHt.sizes_trueCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:07:07.125686+00:00
-- url     : https://prove2.me/theorems/b67aa2c0-8c15-550f-b10e-4b555baf66a7
-- title:
--   Core Ht: sizes true Cols
-- statement:
--   The Core Ht construction uses the sizes true Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueColumnsPrimeWeightSizes.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueColumnsPrimeWeightSizes.lean#L11-L25

import Mathlib
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_39.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnWeightSpreadLeTwoMulScaleStatement
import Definitions.hex_fe.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WtsOkAndSizes
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLeLOfLeCond
import Definitions.hex_4a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsPrimeWeightSizes
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE

theorem GlobalTheory.CoreHt.sizes_trueCols : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (h : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l)) (L : SizeData₂ (I.rec7 l Z)) (CY : ℝ), HtRowsS L CY → 8 ≤ L.sc.X' → 2 ≤ L.sc.x → (∀ u, 4 * L.sc.a < (((I.rec7 l Z).mem u).A.T : ℝ)) → Formalism.L2.Col.Sizes (B.primes X) B.wts L.sc.a := by sorry
