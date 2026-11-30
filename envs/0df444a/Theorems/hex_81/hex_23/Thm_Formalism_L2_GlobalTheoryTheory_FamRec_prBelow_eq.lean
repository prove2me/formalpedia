-- Prove2me | Theorems.hex_81.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_eq
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.prBelow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:15.760796+00:00
-- url     : https://prove2.me/theorems/8123b71c-50db-5305-a6c6-b7eca627e376
-- title:
--   Fam Rec: pr Below eq
-- statement:
--   The Fam Rec construction uses the pr Below eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L16-L19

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.prBelow_eq (D : D7) (z : slopeLatticeData.FinPl D.what₂.LL) :
    LChain2.prBelow z = D.what₂.places.resChar (plB D z) := by sorry
