-- Prove2me | Theorems.hex_c4.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lE_eq
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.lE_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:55:37.758763+00:00
-- url     : https://prove2.me/theorems/c42eb61a-037b-4a31-8d5c-d04d751ba913
-- title:
--   Fam Rec: l E eq
-- statement:
--   The Fam Rec construction uses the l E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L37-L40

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.lE_eq (D : D7) (z : slopeLatticeData.FinPl D.what₂.LL) :
    LChain2.lE z = SizeData₂.lwP (plB D z) * (D.what₂.places.ramIdx (plB D z) : ℝ) := by sorry
