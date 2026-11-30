-- Prove2me | Theorems.hex_7a.hex_97.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_integrable_of_local
-- name    : Formalism.MainNotions.BridgeLemma.spherical_function_integrable_of_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:50.779421+00:00
-- url     : https://prove2.me/theorems/7a971fea-368b-545a-9f29-c6e573d82938
-- title:
--   Bridge Lemma: spherical function integrable of local
-- statement:
--   The Bridge Lemma construction uses the spherical function integrable of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L156-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L156-L161

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf

theorem Formalism.MainNotions.BridgeLemma.spherical_function_integrable_of_local (D : Formalism.BasicNotions.D7) (hL : MatrixCoefficientIntegrable D) (n₀ : ℕ) (A : ℝ) (X : CData) (hX : X.HypB n₀ A)
    (h1 : X.GapAboveThreeHalvesPower) : Integrable (phOf X.I X.σ X.w) (Measure.pi fun v => Formalism.REAL.muG (X.I.ε v)) := by sorry
