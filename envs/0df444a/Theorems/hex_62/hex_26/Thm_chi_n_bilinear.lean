-- Prove2me | Theorems.hex_62.hex_26.Thm_chi_n_bilinear
-- name    : chi_n_bilinear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:57:39.65176+00:00
-- url     : https://prove2.me/theorems/6226ebb7-6516-5fea-b157-9c706cadd6b8
-- title:
--   chi n bilinear: chi n bilinear
-- statement:
--   The chi n bilinear construction uses the chi n bilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/NormChiNBi.lean#L3-L4
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/NormChiNBi.lean#L3-L4

import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem chi_n_bilinear {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Formalism.L2.SG.NormCut.ChiNBi X := by sorry
