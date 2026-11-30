-- Prove2me | Theorems.hex_9a.hex_56.Thm_Formalism_MainNotions_StandardLattice_theorem_three_of_explicit_and_compact
-- name    : Formalism.MainNotions.StandardLattice.theorem_three_of_explicit_and_compact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:09:15.127827+00:00
-- url     : https://prove2.me/theorems/9a56b5fe-6b8f-5890-b48c-5ffd11cf5dfa
-- title:
--   Standard Lattice: theorem three of explicit and compact
-- statement:
--   The Standard Lattice construction uses the theorem three of explicit and compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L354-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L354-L402

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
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
open scoped ENNReal
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder

theorem Formalism.MainNotions.StandardLattice.theorem_three_of_explicit_and_compact (D : D7) (C3 : ℝ) (hC : 8192 ≤ C3) (hS : DiscreteSeriesDegreeBoundsOfGap D) (hZ : FormalDegreeComparisonCompactCase D) : RepresentationDimensionGeneral D C3 := by sorry
