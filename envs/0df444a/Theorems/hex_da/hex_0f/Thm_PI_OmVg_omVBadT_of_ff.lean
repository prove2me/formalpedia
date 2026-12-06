-- Prove2me | Theorems.hex_da.hex_0f.Thm_PI_OmVg_omVBadT_of_ff
-- name    : PI.OmVg.omVBadT_of_ff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:07:21.046628+00:00
-- url     : https://prove2.me/theorems/da0fb86a-83b4-52dc-89c6-fa5cf2147b5b
-- title:
--   Om Vg: om VBad T of ff
-- statement:
--   The Om Vg construction uses the om VBad T of ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVBadTOfFfX.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVBadTOfFfX.lean#L20-L22

import Mathlib
import Definitions.hex_fd.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_LocalGramMatrixCorankOne
import Definitions.hex_ef.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfRestX
import Definitions.hex_16.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFfX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVg
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain PI.OmLocU PI.OmVd Formalism.L2.SG.Pf.NcVal.OmVSt
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem PI.OmVg.omVBadT_of_ff (hStd : OmVStd X ψ) (hLat : OmVLat X) (hGram : OmVGram X u')
    (hFI : FFInertB) (hFS : FFSplitB) : OmVBadT X u' ψ := by sorry
