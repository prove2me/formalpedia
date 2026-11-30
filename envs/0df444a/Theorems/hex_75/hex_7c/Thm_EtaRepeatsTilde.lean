-- Prove2me | Theorems.hex_75.hex_7c.Thm_EtaRepeatsTilde
-- name    : EtaRepeatsTilde
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:00:05.54719+00:00
-- url     : https://prove2.me/theorems/757c4d60-be97-59a8-bf1f-81b06842f42b
-- title:
--   Eta Repeats Tilde: Eta Repeats Tilde
-- statement:
--   The Eta Repeats Tilde construction uses the Eta Repeats Tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EtaRepeatsTilde.lean#L16-L117
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EtaRepeatsTilde.lean#L16-L117

import Definitions.hex_ee.hex_f2.Def_Tablet_psiTilde
import Definitions.hex_d0.hex_43.Def_Tablet_PSFamily
import Definitions.hex_7a.hex_8e.Def_Tablet_CurveLenMeasurable
import Definitions.hex_3c.hex_90.Def_Tablet_CurveRestrictTotAgrees
import Definitions.hex_49.hex_e0.Def_Tablet_CurveScaledEvalMeasurable
import Definitions.hex_20.hex_81.Def_Tablet_CurveRestrictTotMeasurable
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_73.hex_8c.Def_Tablet_EtaRepeats
import Definitions.hex_34.hex_7d.Def_Tablet_PsiReindex
import Definitions.hex_e3.hex_2e.Def_Tablet_PsiReindexTilde
import Definitions.hex_e3.hex_a2.Def_Tablet_PsiTildeMeasurable
import Definitions.hex_d1.hex_63.Def_Tablet_EtaRepeatsTilde
import Theorems.hex_fb.hex_ef.Thm_CurveLenMeasurable
import Theorems.hex_8f.hex_ab.Thm_CurveRestrictTotAgrees
import Theorems.hex_90.hex_d8.Thm_CurveRestrictTotMeasurable
import Theorems.hex_9d.hex_83.Thm_CurveScaledEvalMeasurable
import Theorems.hex_31.hex_b1.Thm_EtaRepeats
import Theorems.hex_de.hex_98.Thm_PsiReindex
import Theorems.hex_be.hex_d4.Thm_PsiReindexTilde
import Theorems.hex_8c.hex_8c.Thm_PsiTildeMeasurable

set_option autoImplicit false
open MeasureTheory

theorem EtaRepeatsTilde {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (T : Form1 E → ℝ) (F : PSFamily T)
    (m : ℕ) (hm : 0 < m) (Q : Finset E) (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (l : ℕ) (hl : 0 < l) :
    ∫ γ, (l : ℝ)⁻¹ * psiTilde (m * l) Q ε C γ ∂(F.eta l)
      = ∫ γ, psiTilde m Q ε C γ ∂(F.eta 1) := by sorry
