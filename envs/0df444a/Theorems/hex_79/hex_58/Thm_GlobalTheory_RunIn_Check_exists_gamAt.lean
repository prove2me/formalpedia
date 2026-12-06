-- Prove2me | Theorems.hex_79.hex_58.Thm_GlobalTheory_RunIn_Check_exists_gamAt
-- name    : GlobalTheory.RunIn.Check.exists_gamAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:19:43.096738+00:00
-- url     : https://prove2.me/theorems/79583eb5-8333-5184-a10f-dc3c337f8f17
-- title:
--   Check: exists gam At
-- statement:
--   The Check construction uses the exists gam At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L135-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L135-L156

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.RunIn.Check.exists_gamAt (T : Core D) (hQ : T.Q.Pins) : ∃ T' : Core D, T'.Q = T.Q ∧ GamAt T' ∧
    ∀ j, InR D j → ∀ σ, GoodEmb T'.Q.c σ → IsUnf (T'.U j σ) ∧ Nonempty (T'.U j σ).Comp := by sorry
