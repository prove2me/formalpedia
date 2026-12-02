-- Prove2me | Theorems.hex_93.hex_af.Thm_Formalism_MainNotions_SumRepresentations_multiplicity_statement_iff_reduced
-- name    : Formalism.MainNotions.SumRepresentations.multiplicity_statement_iff_reduced
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:22.292716+00:00
-- url     : https://prove2.me/theorems/93af82fa-10d9-53fc-82d9-524b0766e61d
-- title:
--   Sum Representations: multiplicity statement iff reduced
-- statement:
--   The Sum Representations construction uses the multiplicity statement iff reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1613-L1614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1613-L1614

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology

theorem Formalism.MainNotions.SumRepresentations.multiplicity_statement_iff_reduced (D : D7) (hInt : Rows.IsotInternal D.what₂) (h42 : Conclusion42 D) : ConclusionZ D ↔ ReducedMultiplicityStatement D := by sorry
