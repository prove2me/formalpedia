-- Prove2me | Theorems.hex_c1.hex_91.Thm_Formalism_L2_qPl_tup
-- name    : Formalism.L2.qPl_tup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:50:40.903105+00:00
-- url     : https://prove2.me/theorems/c19196e5-059d-44dc-b6f2-b0f99bae5750
-- title:
--   L2: q Pl tup
-- statement:
--   The L2 construction uses the q Pl tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/LevelQ.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/LevelQ.lean#L12-L27

import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_f9.hex_81.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LevelQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.L2
variable {D : D7} {C : Host.CharFrame D} {nch : NChoice D}

theorem Formalism.L2.qPl_tup (Tp : Host.TupTied D C nch) (μ : D.what₂.Tup) (j : Fin D.R.m) :
    qPl D (Tp.tup μ j) = {v | v ∉ gPl D ∧ ∃ w : PlE D.host, NG.OverPl w v ∧ ¬ (Tp.xi μ).UnrAt w} := by sorry
