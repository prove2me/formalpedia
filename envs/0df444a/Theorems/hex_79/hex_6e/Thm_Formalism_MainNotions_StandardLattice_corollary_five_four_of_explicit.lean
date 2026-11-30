-- Prove2me | Theorems.hex_79.hex_6e.Thm_Formalism_MainNotions_StandardLattice_corollary_five_four_of_explicit
-- name    : Formalism.MainNotions.StandardLattice.corollary_five_four_of_explicit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:47:53.277203+00:00
-- url     : https://prove2.me/theorems/796ed85d-7ccd-5513-a40c-c808d7a444d1
-- title:
--   Standard Lattice: corollary five four of explicit
-- statement:
--   The Standard Lattice construction uses the corollary five four of explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L157-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L157-L200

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

theorem Formalism.MainNotions.StandardLattice.corollary_five_four_of_explicit (D : D7) (sc : Scale) (C0 CY : ℝ) (h5 : Conclusion5Sharp D sc C0 CY) : VandermondeCountExplicit D sc C0 CY := by sorry
