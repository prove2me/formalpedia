-- Prove2me | Theorems.hex_d2.hex_2f.Thm_Formalism_MainNotions_SumRepresentations_split_of_charpoly
-- name    : Formalism.MainNotions.SumRepresentations.split_of_charpoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:36:26.644548+00:00
-- url     : https://prove2.me/theorems/d22fca0c-508a-5c98-980c-27b83dd3cd9d
-- title:
--   Sum Representations: split of charpoly
-- statement:
--   The Sum Representations construction uses the split of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1332-L1360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1332-L1360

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

theorem Formalism.MainNotions.SumRepresentations.split_of_charpoly [CharZero k] {r t : ℕ} (ht : t ≠ 0) (ρ : Γ →* GL (Fin (r + t)) k) (χ : Γ →* kˣ)
    (hfin : (Set.range ρ).Finite)
    (hch : ∀ γ, ((ρ γ : GL _ _) : Matrix (Fin (r + t)) (Fin (r + t)) k).charpoly =
      (X - 1) ^ r * (X - C (χ γ : k)) ^ t) :
    ∃ Pm : GL (Fin (r + t)) k, ∀ γ, ((Pm⁻¹ * ρ γ * Pm : GL _ _) : Matrix (Fin (r + t)) (Fin (r + t)) k) =
      Matrix.diagonal (fun j : Fin (r + t) => if (j : ℕ) < r then 1 else (χ γ : k)) := by sorry
