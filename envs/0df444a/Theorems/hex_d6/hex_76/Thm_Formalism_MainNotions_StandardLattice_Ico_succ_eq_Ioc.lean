-- Prove2me | Theorems.hex_d6.hex_76.Thm_Formalism_MainNotions_StandardLattice_Ico_succ_eq_Ioc
-- name    : Formalism.MainNotions.StandardLattice.Ico_succ_eq_Ioc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:00:29.703236+00:00
-- url     : https://prove2.me/theorems/d67671d0-f1dc-5b96-8a5f-21c62185a5e7
-- title:
--   Standard Lattice: Ico succ eq Ioc
-- statement:
--   The Standard Lattice construction uses the Ico succ eq Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L7-L10

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.Ico_succ_eq_Ioc (a b : ℕ) : Ico (a + 1) (b + 1) = Ioc a b := by sorry
