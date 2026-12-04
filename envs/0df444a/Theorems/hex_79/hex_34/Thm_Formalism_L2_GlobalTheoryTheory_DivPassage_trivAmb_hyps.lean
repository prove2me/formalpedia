-- Prove2me | Theorems.hex_79.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_trivAmb_hyps
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage.trivAmb_hyps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:58:09.385473+00:00
-- url     : https://prove2.me/theorems/7934f4c9-c5a6-52dd-a834-a274ce1fcbcd
-- title:
--   Div Passage: triv Amb hyps
-- statement:
--   The Div Passage construction uses the triv Amb hyps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L276-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L276-L332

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

theorem Formalism.L2.GlobalTheoryTheory.DivPassage.trivAmb_hyps (S : IndefData Df) (N : IndefNum Bs) (hX : ∀ v, IsUnit (S.XE v).det)
    (hL : Submodule.IsLattice K S.RR) (hne : S.RR ≠ ⊥) (hla : 0 ≤ N.la) (hde : 0 ≤ N.de) :
    (trivAmb S).FramesG ∧ (trivAmb S).LatG ∧
    (trivAmb S).EmbAt (trivAmb S).ι0 (trivAmb S).ep0 (trivAmb S).h0 S.XE ∧
    (trivAmb S).EmbAt (trivAmb S).ι1 (trivAmb S).ep1 (trivAmb S).h1 S.XE ∧
    (trivAmb S).SandAt (trivAmb S).ι0 (trivAmb S).ep0 (trivAmb S).h0 S.RR ∧
    (trivAmb S).SandAt (trivAmb S).ι1 (trivAmb S).ep1 (trivAmb S).h1 S.RR ∧
    (trivAmb S).Sizes N.la ∧ (trivAmb S).Ranks ∧ (trivAmb S).Deg0 ∧ (trivAmb S).Deg1 ∧ (trivAmb S).MaxT ∧
    (trivAmb S).Mult N.de ∧ (trivAmb S).RowsG := by sorry
