-- Prove2me | Theorems.hex_57.hex_7e.Thm_GlobalTheory_ConstTermZalg_good_integrable
-- name    : GlobalTheory.ConstTermZalg.good_integrable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:17.041346+00:00
-- url     : https://prove2.me/theorems/577e9d92-4329-516d-88fb-079290025a31
-- title:
--   Const Term Zalg: good integrable
-- statement:
--   The Const Term Zalg construction uses the good integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermCenterActionSmoothForm.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermCenterActionSmoothForm.lean#L34-L39

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_92.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermCenterActionSmoothForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Topology
open GlobalTheory GlobalTheory.ConstTermZalg
open GlobalTheory.ConstTermSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.ConstTermZalg.good_integrable {r : ℕ} [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)]
    (ν : Measure (BlockIx a r → Ad E)) [IsFiniteMeasure ν] {φ : Sm E a} (h : Good φ) (g : GA E a) :
    Integrable (fun x => φ.1 (unip x * g)) ν := by sorry
