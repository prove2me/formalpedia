-- Prove2me | Theorems.hex_d8.hex_37.Thm_Formalism_L2_Pj_autMk_measurable
-- name    : Formalism.L2.Pj.autMk_measurable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:04.389134+00:00
-- url     : https://prove2.me/theorems/d8375d17-e472-5729-b9c5-3256765f186e
-- title:
--   Pj: aut Mk measurable
-- statement:
--   The Pj construction uses the aut Mk measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L34-L37

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.Pj
variable {D : D7}

theorem Formalism.L2.Pj.autMk_measurable (V : HSp D) : Measurable (autMk V) := by sorry
