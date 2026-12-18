-- Prove2me | Theorems.hex_74.hex_28.Thm_GlobalTheory_LowDat_Quot_finrank_exact
-- name    : GlobalTheory.LowDat.Quot.finrank_exact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:52:08.06678+00:00
-- url     : https://prove2.me/theorems/7428efe1-af3c-51d9-b5d7-d7656b91ca8a
-- title:
--   Quot: finrank exact
-- statement:
--   The Quot construction uses the finrank exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L165-L170

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PEqQOfNeg
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowDat GlobalTheory.LowDat.Quot

theorem GlobalTheory.LowDat.Quot.finrank_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module.Finite ℤ B]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : ∀ y, g y = 0 ↔ ∃ x, f x = y) : Module.finrank ℤ B = Module.finrank ℤ A + Module.finrank ℤ C := by sorry
