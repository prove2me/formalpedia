-- Prove2me | Theorems.hex_51.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_lattice_zero_eq_dual_size
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.card_lattice_zero_eq_dual_size
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:19:29.75849+00:00
-- url     : https://prove2.me/theorems/51a48da2-c3ce-561f-b6a3-d6f4fd10aadf
-- title:
--   Fam Rec: card lattice zero eq dual size
-- statement:
--   The Fam Rec construction uses the card lattice zero eq dual size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L720-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L720-L722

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
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.card_lattice_zero_eq_dual_size (u : D.what₂.Word) : Fintype.card ((D.fm u).lat 0).ι = D.duS u := by sorry
