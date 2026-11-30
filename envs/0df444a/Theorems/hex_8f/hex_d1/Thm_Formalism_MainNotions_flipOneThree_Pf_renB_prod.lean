-- Prove2me | Theorems.hex_8f.hex_d1.Thm_Formalism_MainNotions_flipOneThree_Pf_renB_prod
-- name    : Formalism.MainNotions.flipOneThree.Pf.renB_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:02:54.09657+00:00
-- url     : https://prove2.me/theorems/8fd1d1f0-2ff9-5eae-aace-47e14a376158
-- title:
--   Pf: ren B prod
-- statement:
--   The Pf construction uses the ren B prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L42-L48

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {K : Type} [Field K] {S α : Type} [Fintype S]

theorem Formalism.MainNotions.flipOneThree.Pf.renB_prod {k n : ℕ} (v t : S → MvPolynomial (Fin k × Fin n) K) :
    renB K S (Fin k × Fin n) true (∏ s, blockEmb K s (v s)) * renB K S (Fin k × Fin n) false (∏ s, blockEmb K s (t s)) =
      ∏ s, rename (fun x : Bool × (Fin k × Fin n) => (s, x)) (blockEmb K true (v s) * blockEmb K false (t s)) := by sorry
