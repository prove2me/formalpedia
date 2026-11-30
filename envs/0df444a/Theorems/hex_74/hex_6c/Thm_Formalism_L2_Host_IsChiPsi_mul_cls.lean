-- Prove2me | Theorems.hex_74.hex_6c.Thm_Formalism_L2_Host_IsChiPsi_mul_cls
-- name    : Formalism.L2.Host.IsChiPsi.mul_cls
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:21:45.182698+00:00
-- url     : https://prove2.me/theorems/746c51fd-2ff5-5a34-9eb1-1109f44d435b
-- title:
--   Is Chi Psi: mul cls
-- statement:
--   The Is Chi Psi construction uses the mul cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L116-L117

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}

theorem Formalism.L2.Host.IsChiPsi.mul_cls {χ ξ : HChar H.E} (h : IsChiPsi H χ) (hξ : IsClsF H ξ) : IsChiPsi H (χ * ξ) := by sorry
