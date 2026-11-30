-- Prove2me | Theorems.hex_b1.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_SOf_plF
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.mem_SOf_plF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:42:48.99499+00:00
-- url     : https://prove2.me/theorems/b1e41721-dfef-5d41-bc64-b162ee06a69e
-- title:
--   Fam Rec: mem SOf pl F
-- statement:
--   The Fam Rec construction uses the mem SOf pl F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L65-L66

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.mem_SOf_plF (w : D.what₂.places.Pl) : plF D w ∈ SOf L ↔ D.what₂.places.resChar w ∈ prOf L := by sorry
