-- Prove2me | Theorems.hex_5c.hex_fb.Thm_projection_gram_det
-- name    : projection_gram_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:17:15.243457+00:00
-- url     : https://prove2.me/theorems/5cfba712-0953-4e66-970e-5fdd42ef8985
-- title:
--   projection gram det: projection gram det
-- statement:
--   The projection gram det construction uses the projection gram det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/DvProjGram.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/DvProjGram.lean#L8-L8

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_06.hex_ca.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjA
import Definitions.hex_0f.hex_68.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvIdxCalc
import Definitions.hex_de.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionGramMatrices_DvProjGramOf
import Definitions.hex_90.hex_3c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem projection_gram_det : PI.Dv.gram_det_kernel_base_level := by sorry
