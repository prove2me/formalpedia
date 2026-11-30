-- Prove2me | Theorems.hex_d4.hex_cc.Thm_GlobalTheory_GamMul_box_eq_standard_box
-- name    : GlobalTheory.GamMul.box_eq_standard_box
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:09.086045+00:00
-- url     : https://prove2.me/theorems/d4cc0709-18a6-5fdd-8f8f-0f1c409e5bd3
-- title:
--   Gam Mul: box eq standard box
-- statement:
--   The Gam Mul construction uses the box eq standard box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralIntegrableLinear.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralIntegrableLinear.lean#L14-L15

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_4b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBicharPairing
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralIntegrableLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
noncomputable section
open GlobalTheory GlobalTheory.GamMul
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GamMul.box_eq_standard_box (p q : ℕ) (c : kˣ) :
    box p q c = (GlobalTheory.LocMod.Inhab.box (Fin p) (Fin q) c : Set (Matrix (Fin p) (Fin q) k)) := by sorry
