-- Prove2me | Theorems.hex_78.hex_13.Thm_GlobalTheory_PinNum_xiR_pos_le_one
-- name    : GlobalTheory.PinNum.xiR_pos_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:29:38.267197+00:00
-- url     : https://prove2.me/theorems/7813d333-50fa-5c2a-b21a-7f2aa9c17c32
-- title:
--   Pin Num: xi R pos le one
-- statement:
--   The Pin Num construction uses the xi R pos le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/NumericalConsequencesOfPins.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/NumericalConsequencesOfPins.lean#L43-L64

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

theorem GlobalTheory.PinNum.xiR_pos_le_one (D : D7) (Q : Par D) (h : Q.PinHost) : 0 < xiR D ∧ xiR D ≤ 1 := by sorry
