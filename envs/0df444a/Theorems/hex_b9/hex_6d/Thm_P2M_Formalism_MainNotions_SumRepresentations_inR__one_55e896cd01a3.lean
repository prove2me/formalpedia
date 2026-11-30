-- Prove2me | Theorems.hex_b9.hex_6d.Thm_P2M_Formalism_MainNotions_SumRepresentations_inR__one_55e896cd01a3
-- name    : P2M_Formalism_MainNotions_SumRepresentations_inR__one_55e896cd01a3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:13:40.256024+00:00
-- url     : https://prove2.me/theorems/b96dbea7-753c-4d39-8fc8-74907cee464d
-- title:
--   P2 M Formalism Main Notions Sum Representations in R  one 55e896cd01a3: P2 M Formalism Main Notions Sum Representations in R  one 55e896cd01a3
-- statement:
--   The P2 M Formalism Main Notions Sum Representations in R  one 55e896cd01a3 construction uses the P2 M Formalism Main Notions Sum Representations in R  one 55e896cd01a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L704-L705
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L704-L705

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}

theorem P2M_Formalism_MainNotions_SumRepresentations_inR__one_55e896cd01a3 : InR' N r S 1 := by sorry

alias «Formalism».«MainNotions».«SumRepresentations».«inR'_one» := P2M_Formalism_MainNotions_SumRepresentations_inR__one_55e896cd01a3
