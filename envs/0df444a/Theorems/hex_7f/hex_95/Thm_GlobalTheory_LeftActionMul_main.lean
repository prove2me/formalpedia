-- Prove2me | Theorems.hex_7f.hex_95.Thm_GlobalTheory_LeftActionMul_main
-- name    : GlobalTheory.LeftActionMul.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:17.318463+00:00
-- url     : https://prove2.me/theorems/7f951e85-1345-5c58-8d58-f63b5a875744
-- title:
--   Left Action Mul: main
-- statement:
--   The Left Action Mul construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LactMul.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LactMul.lean#L24-L27

import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ContinuousIffCrdA
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InvariantProbabilityLatticeQuotientUniqueStatement
import Definitions.hex_88.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LactMul
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LeftActionMul
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.LeftActionMul.main : ∀ {E : Type} [inst : Field E] {r : ℕ} {Ψ : Finset (E →+* ℂ)} (δ δ' : GL (Fin r) E)
    (y : ReciprocityTheory.ChartRestriction.G.FD.Frame Ψ r),
    ReciprocityTheory.ChartRestriction.G.FD.lact (δ * δ') y = ReciprocityTheory.ChartRestriction.G.FD.lact δ (ReciprocityTheory.ChartRestriction.G.FD.lact δ' y) := by sorry
