-- Prove2me | Theorems.hex_a4.hex_f0.Thm_Formalism_MainNotions_SumRepresentations_quad_of_split
-- name    : Formalism.MainNotions.SumRepresentations.quad_of_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:11:32.061086+00:00
-- url     : https://prove2.me/theorems/a4f0afd7-7a90-4bed-b7e9-bde43c193bf2
-- title:
--   Sum Representations: quad of split
-- statement:
--   The Sum Representations construction uses the quad of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L802-L820
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L802-L820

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

theorem Formalism.MainNotions.SumRepresentations.quad_of_split {w : PlE H} {x : N.X i} (h : SplitI N r w x) (γ' γ : GE N)
    (hγ' : γ' ∈ Ine (F := H.E) (N.plOm.1 w)) (hγ : γ ∈ Ine (F := H.E) (N.plOm.1 w)) :
    (((r x γ' : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - 1) *
      (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - chi1 N i γ • 1) = 0 := by sorry
