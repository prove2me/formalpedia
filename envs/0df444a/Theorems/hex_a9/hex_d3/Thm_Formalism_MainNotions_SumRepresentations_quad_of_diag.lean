-- Prove2me | Theorems.hex_a9.hex_d3.Thm_Formalism_MainNotions_SumRepresentations_quad_of_diag
-- name    : Formalism.MainNotions.SumRepresentations.quad_of_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:25:12.117938+00:00
-- url     : https://prove2.me/theorems/a9d3de5d-487e-42b4-928f-fada80730884
-- title:
--   Sum Representations: quad of diag
-- statement:
--   The Sum Representations construction uses the quad of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L750-L786
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L750-L786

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

theorem Formalism.MainNotions.SumRepresentations.quad_of_diag {K : Type} [Field K] {n : ℕ} (P : GL (Fin n) K) (M M' : Matrix (Fin n) (Fin n) K)
    (d d' : Fin n → K) (c : K)
    (h : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M * (P : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal d)
    (h' : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M' * (P : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal d')
    (hz : ∀ k, (d' k - 1) * (d k - c) = 0) : (M' - 1) * (M - c • (1 : Matrix (Fin n) (Fin n) K)) = 0 := by sorry
