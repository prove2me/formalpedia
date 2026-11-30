-- Prove2me | Theorems.hex_c7.hex_fe.Thm_Formalism_L2_Pj_finVol_of_volTie
-- name    : Formalism.L2.Pj.finVol_of_volTie
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:08:16.915002+00:00
-- url     : https://prove2.me/theorems/c7fe902e-8ff2-44f0-8904-84d4ad32e71d
-- title:
--   Pj: fin Vol of vol Tie
-- statement:
--   The Pj construction uses the fin Vol of vol Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L49-L52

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

theorem Formalism.L2.Pj.finVol_of_volTie (h : VolTieG D) (V : HSp D) (hs : V.SigOK) : FinVol V := by sorry
