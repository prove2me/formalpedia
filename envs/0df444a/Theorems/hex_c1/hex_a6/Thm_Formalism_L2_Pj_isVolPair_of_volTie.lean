-- Prove2me | Theorems.hex_c1.hex_a6.Thm_Formalism_L2_Pj_isVolPair_of_volTie
-- name    : Formalism.L2.Pj.isVolPair_of_volTie
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:38.727915+00:00
-- url     : https://prove2.me/theorems/c1a64338-491b-5d2e-bfee-c073c10ae45c
-- title:
--   Pj: is Vol Pair of vol Tie
-- statement:
--   The Pj construction uses the is Vol Pair of vol Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L24-L27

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

theorem Formalism.L2.Pj.isVolPair_of_volTie (h : VolTieG D) (V : HSp D) (hs : V.SigOK) : VolPairEx V := by sorry
