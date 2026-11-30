-- Prove2me | Theorems.hex_9c.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ioPr_nonneg
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.ioPr_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:13:21.336767+00:00
-- url     : https://prove2.me/theorems/9c2ad8e1-7b40-541a-9d56-68568c80bdcd
-- title:
--   Fam Rec: io Pr nonneg
-- statement:
--   The Fam Rec construction uses the io Pr nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L855-L858
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L855-L858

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.ioPr_nonneg (hio : IoPrime L) (hio0 : ∀ w, 0 ≤ L.io w) (z : slopeLatticeData.FinPl D.what₂.LL) :
    0 ≤ ioPr L (LChain2.prBelow z) := by sorry
