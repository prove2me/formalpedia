-- Prove2me | Theorems.hex_cf.hex_91.Thm_GlobalTheory_PinNum_finrank_host
-- name    : GlobalTheory.PinNum.finrank_host
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:16:30.630362+00:00
-- url     : https://prove2.me/theorems/cf91ea6d-b092-463d-9abd-c05aa29fb763
-- title:
--   Pin Num: finrank host
-- statement:
--   The Pin Num construction uses the finrank host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/NumericalConsequencesOfPins.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/NumericalConsequencesOfPins.lean#L35-L41

import Mathlib
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_56.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_DimAddCardFlagVar
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.PinNum

theorem GlobalTheory.PinNum.finrank_host (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by sorry
