-- Prove2me | Theorems.hex_a2.hex_23.Thm_Formalism_L2_Rows_kaTied_iff_kapDef
-- name    : Formalism.L2.Rows.kaTied_iff_kapDef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:13:57.464636+00:00
-- url     : https://prove2.me/theorems/a2236b09-5791-593a-94a7-3557743c5ff4
-- title:
--   Rows: ka Tied iff kap Def
-- statement:
--   The Rows construction uses the ka Tied iff kap Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L132-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L132-L145

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host

theorem Formalism.L2.Rows.kaTied_iff_kapDef (D : D7) : KappaCompatible D ↔ DV.KapDef D := by sorry
