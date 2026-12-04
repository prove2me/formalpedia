-- Prove2me | Theorems.hex_8c.hex_50.Thm_GlobalTheory_HCF_expSol_eq_zero_of_eqOn_Ioo
-- name    : GlobalTheory.HCF.expSol_eq_zero_of_eqOn_Ioo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:07:32.455465+00:00
-- url     : https://prove2.me/theorems/8c50581c-bbe9-59c7-90ac-f377616f1395
-- title:
--   HCF: exp Sol eq zero of eq On Ioo
-- statement:
--   The HCF construction uses the exp Sol eq zero of eq On Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialEqZeroOfEqOnIoo.lean#L6-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialEqZeroOfEqOnIoo.lean#L6-L39

import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_d4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIoo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory GlobalTheory.HCF

theorem GlobalTheory.HCF.expSol_eq_zero_of_eqOn_Ioo :
    ∀ (l : List ℂ) (f : ℝ → ℂ), f ∈ expSol l → ∀ s t : ℝ, s < t → (∀ x ∈ Set.Ioo s t, f x = 0) → f = 0 := by sorry
