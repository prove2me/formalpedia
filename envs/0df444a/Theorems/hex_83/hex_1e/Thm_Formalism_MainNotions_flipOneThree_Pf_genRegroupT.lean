-- Prove2me | Theorems.hex_83.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_genRegroupT
-- name    : Formalism.MainNotions.flipOneThree.Pf.genRegroupT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:03:35.075535+00:00
-- url     : https://prove2.me/theorems/831e0fdd-6581-5767-a640-d9b2e227090b
-- title:
--   Pf: gen Regroup T
-- statement:
--   The Pf construction uses the gen Regroup T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ProdSmulPowT.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ProdSmulPowT.lean#L42-L50

import Definitions.hex_c2.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeMapsOfFunctorComparison
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_32.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ProdSmulPowT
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {n' k n : ℕ} (TT : Finset (Fin n'))

theorem Formalism.MainNotions.flipOneThree.Pf.genRegroupT (F : TT × Bool → MvPolynomial (Fin k × Fin n) K) :
    ∏ x, blockEmb K x (F x) =
      ∏ s : TT, rename (fun v : Bool × (Fin k × Fin n) => ((s, v.1), v.2)) (∏ b, blockEmb K b (F (s, b))) := by sorry
