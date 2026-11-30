-- Prove2me | Theorems.hex_b6.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sum_SOf
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.sum_SOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:50.886049+00:00
-- url     : https://prove2.me/theorems/b6c15489-2993-5363-8843-ca7cf8018e55
-- title:
--   Fam Rec: sum SOf
-- statement:
--   The Fam Rec construction uses the sum SOf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L82-L97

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.sum_SOf (g : D.what₂.places.Pl → ℝ) (hg : ∀ w, w ∉ L.supp → g w = 0) :
    ∑ z ∈ SOf L, g (plB D z) = ∑ w ∈ L.supp, g w := by sorry
