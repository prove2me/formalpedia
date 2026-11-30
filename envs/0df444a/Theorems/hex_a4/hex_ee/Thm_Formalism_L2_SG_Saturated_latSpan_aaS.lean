-- Prove2me | Theorems.hex_a4.hex_ee.Thm_Formalism_L2_SG_Saturated_latSpan_aaS
-- name    : Formalism.L2.SG.Saturated.latSpan_aaS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:17.94774+00:00
-- url     : https://prove2.me/theorems/a4eeb906-c153-5f34-acf2-9f0b1e9189b8
-- title:
--   Saturated: lat Span aa S
-- statement:
--   The Saturated construction uses the lat Span aa S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L361-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L361-L361

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.L2.SG.Saturated.latSpan_aaS {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) : latSpan (aaS D) F0.e = XS D F0 := by sorry
