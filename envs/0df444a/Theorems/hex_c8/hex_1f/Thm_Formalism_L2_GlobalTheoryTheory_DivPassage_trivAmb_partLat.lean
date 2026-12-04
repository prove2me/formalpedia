-- Prove2me | Theorems.hex_c8.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_trivAmb_partLat
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage.trivAmb_partLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:58:03.443862+00:00
-- url     : https://prove2.me/theorems/c81f8878-4e8b-509a-8a0b-1914a1ef00e5
-- title:
--   Div Passage: triv Amb part Lat
-- statement:
--   The Div Passage construction uses the triv Amb part Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L255-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L255-L260

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}

theorem Formalism.L2.GlobalTheoryTheory.DivPassage.trivAmb_partLat (S : IndefData Df) : (trivAmb S).partLat (trivAmb S).ep0 = S.RR := by sorry
