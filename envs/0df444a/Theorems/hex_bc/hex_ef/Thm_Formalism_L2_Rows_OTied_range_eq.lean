-- Prove2me | Theorems.hex_bc.hex_ef.Thm_Formalism_L2_Rows_OTied_range_eq
-- name    : Formalism.L2.Rows.OTied.range_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:14:50.726269+00:00
-- url     : https://prove2.me/theorems/bcefbf6d-e85d-5b7f-8dcb-8edca3c36414
-- title:
--   OTied: range eq
-- statement:
--   The OTied construction uses the range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L37-L38

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open Formalism.L2.Rows.OTied
variable {D : D7} {T : HostTied D} {C : CharFrame D} (X : OTied D T C)

theorem Formalism.L2.Rows.OTied.range_eq : ((toQb D T).range : Set Qb) = OsQ (KsQ D T C X.pieces) := by sorry
