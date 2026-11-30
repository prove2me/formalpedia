-- Prove2me | Theorems.hex_8e.hex_1e.Thm_Formalism_MainNotions_StandardLattice_theorem_three_sigma_holds
-- name    : Formalism.MainNotions.StandardLattice.theorem_three_sigma_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:04:09.490395+00:00
-- url     : https://prove2.me/theorems/8e1e12d3-77b8-5251-a780-12ce8a81d115
-- title:
--   Standard Lattice: theorem three sigma holds
-- statement:
--   The Standard Lattice construction uses the theorem three sigma holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L20-L47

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
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace

theorem Formalism.MainNotions.StandardLattice.theorem_three_sigma_holds (D : D7) : SigmaDegreeBoundOfDiscreteSeriesBounds D := by sorry
