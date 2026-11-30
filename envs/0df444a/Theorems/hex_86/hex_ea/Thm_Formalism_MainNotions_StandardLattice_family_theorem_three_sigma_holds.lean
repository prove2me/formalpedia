-- Prove2me | Theorems.hex_86.hex_ea.Thm_Formalism_MainNotions_StandardLattice_family_theorem_three_sigma_holds
-- name    : Formalism.MainNotions.StandardLattice.family_theorem_three_sigma_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:11:11.84294+00:00
-- url     : https://prove2.me/theorems/86ea1eae-2f55-56a8-9f79-fff54039ed77
-- title:
--   Standard Lattice: family theorem three sigma holds
-- statement:
--   The Standard Lattice construction uses the family theorem three sigma holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PartFiveExplicitOfPropositions.lean#L49-L55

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

theorem Formalism.MainNotions.StandardLattice.family_theorem_three_sigma_holds {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : FamilySigmaStatement Fm := by sorry
