-- Prove2me | Theorems.hex_d9.hex_d9.Thm_P2M_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_rest__bd666536f392
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_rest__bd666536f392
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:48:56.050576+00:00
-- url     : https://prove2.me/theorems/d9d9c5b3-f841-58e6-b125-90a0ebf5f25f
-- title:
--   P2 M Formalism L2 Global Theory Theory Col Val S col Val Of Tied S of rest  bd666536f392: P2 M Formalism L2 Global Theory Theory Col Val S col Val Of Tied S of rest  bd666536f392
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Col Val S col Val Of Tied S of rest  bd666536f392 construction uses the P2 M Formalism L2 Global Theory Theory Col Val S col Val Of Tied S of rest  bd666536f392 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValOfTiedSOfRest.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValOfTiedSOfRest.lean#L45-L52

import Definitions.hex_e3.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_ClassesLevelZeroNonempty
import Definitions.hex_95.hex_5c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_rest__bd666536f392
    (h : ∀ D : D7, Formalism.L2.Forms.ColsTiedSym D → Formalism.MainNotions.flipTwoThree.adm3 D → ∀ u : D.what₂.Word,
      ∃ rho : D.what₂.Tau → (D.host.E →+* D.what₂.LL), ∀ B : ColBase D u, B.rho = rho → ColRest B) :
    Formalism.MainNotions.RT.ColumnValuationFromTwistCompatibility := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«ColValS».«colValOfTiedS_of_rest'» := P2M_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_rest__bd666536f392
