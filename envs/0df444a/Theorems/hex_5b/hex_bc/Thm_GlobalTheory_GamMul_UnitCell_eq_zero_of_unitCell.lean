-- Prove2me | Theorems.hex_5b.hex_bc.Thm_GlobalTheory_GamMul_UnitCell_eq_zero_of_unitCell
-- name    : GlobalTheory.GamMul.UnitCell.eq_zero_of_unitCell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:43:54.641971+00:00
-- url     : https://prove2.me/theorems/5bbcc1cf-58f1-5728-9a57-b792dbbf5e61
-- title:
--   Unit Cell: eq zero of unit Cell
-- statement:
--   The Unit Cell construction uses the eq zero of unit Cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralVanishesIwahori.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralVanishesIwahori.lean#L27-L51

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_7b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompactStatement
import Definitions.hex_99.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormalStatement
import Definitions.hex_a0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralVanishesIwahori
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.UnitCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem GlobalTheory.GamMul.UnitCell.eq_zero_of_unitCell (I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ) (hI : IsInvIntegral I)
    (h0 : I (Set.indicator {g : GL (Fin m) k | ∃ u ∈ unipB k (Fin m), ∃ c ∈ KO k (Fin m), g = u * c}
      (fun _ => (1 : ℂ))) = 0) (f : GL (Fin m) k → ℂ) (hf : IsTestFun f) : I f = 0 := by sorry
