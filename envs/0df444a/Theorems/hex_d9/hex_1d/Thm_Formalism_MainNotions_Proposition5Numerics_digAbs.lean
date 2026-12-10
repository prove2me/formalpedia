-- Prove2me | Theorems.hex_d9.hex_1d.Thm_Formalism_MainNotions_Proposition5Numerics_digAbs
-- name    : Formalism.MainNotions.Proposition5Numerics.digAbs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:46:25.712615+00:00
-- url     : https://prove2.me/theorems/d91d3dea-9363-5fbe-a497-08eb2f87c9b5
-- title:
--   Proposition5 Numerics: dig Abs
-- statement:
--   The Proposition5 Numerics construction uses the dig Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L144-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L144-L174

import Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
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

theorem Formalism.MainNotions.Proposition5Numerics.digAbs (D : Formalism.BasicNotions.D7) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (S : UniformizedDVR p O) : DigAbs p O := by sorry
