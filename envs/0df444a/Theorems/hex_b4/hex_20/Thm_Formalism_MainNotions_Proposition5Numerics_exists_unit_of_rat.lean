-- Prove2me | Theorems.hex_b4.hex_20.Thm_Formalism_MainNotions_Proposition5Numerics_exists_unit_of_rat
-- name    : Formalism.MainNotions.Proposition5Numerics.exists_unit_of_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:51:05.779961+00:00
-- url     : https://prove2.me/theorems/b4202497-4dcb-5275-bf54-c69fbb0de275
-- title:
--   Proposition5 Numerics: exists unit of rat
-- statement:
--   The Proposition5 Numerics construction uses the exists unit of rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L176-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L176-L190

import Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.Proposition5Numerics.exists_unit_of_rat (p : ℕ) (hp : p.Prime) (S : UniformizedDVR p O) (x : ℚ) (hx : x ≠ 0) (hv : padicValRat p x = 0) :
    ∃ u : O, IsUnit u ∧ algebraMap O (KK O) u = ((x : ℚ) : KK O) := by sorry
