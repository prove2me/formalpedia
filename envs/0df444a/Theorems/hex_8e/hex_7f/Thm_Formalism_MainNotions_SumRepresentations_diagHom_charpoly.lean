-- Prove2me | Theorems.hex_8e.hex_7f.Thm_Formalism_MainNotions_SumRepresentations_diagHom_charpoly
-- name    : Formalism.MainNotions.SumRepresentations.diagHom_charpoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:53:42.742157+00:00
-- url     : https://prove2.me/theorems/8e7f8790-34d5-56c7-b487-eae042ef264f
-- title:
--   Sum Representations: diag Hom charpoly
-- statement:
--   The Sum Representations construction uses the diag Hom charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1326-L1330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1326-L1330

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
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}

theorem Formalism.MainNotions.SumRepresentations.diagHom_charpoly (r t : ℕ) (u : kˣ) :
    ((diagHom k r (r + t) u : GL (Fin (r + t)) k) : Matrix (Fin (r + t)) (Fin (r + t)) k).charpoly =
      (X - 1) ^ r * (X - C (u : k)) ^ t := by sorry
