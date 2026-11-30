-- Prove2me | Theorems.hex_5b.hex_69.Thm_Formalism_MainNotions_StandardLattice_theorem_three_sigma_of_explicit
-- name    : Formalism.MainNotions.StandardLattice.theorem_three_sigma_of_explicit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:11:21.012549+00:00
-- url     : https://prove2.me/theorems/5b699d6a-d7b3-4728-ac57-36e6b04ba15c
-- title:
--   Standard Lattice: theorem three sigma of explicit
-- statement:
--   The Standard Lattice construction uses the theorem three sigma of explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L73-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L73-L89

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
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

theorem Formalism.MainNotions.StandardLattice.theorem_three_sigma_of_explicit (D : D7) (C : ℝ) (hC : 8192 ≤ C) (h : SigmaDegreeTwoSidedBoundOfGap D) : PointsLemma D C := by sorry
