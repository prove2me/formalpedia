-- Prove2me | Theorems.hex_d5.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_star_eq
-- name    : Formalism.MainNotions.BridgeLemma.spherical_function_star_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:54.871687+00:00
-- url     : https://prove2.me/theorems/d51b8d80-866b-5760-a153-c9d99ad10c32
-- title:
--   Bridge Lemma: spherical function star eq
-- statement:
--   The Bridge Lemma construction uses the spherical function star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L230-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L230-L235

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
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
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)

theorem Formalism.MainNotions.BridgeLemma.spherical_function_star_eq (d : ℝ) (σ : G →* (H →L[ℂ] H)) (hU : ∀ g x, ‖σ g x‖ = ‖x‖) (w : H) (g : G) :
    star (phA d σ w g⁻¹) = phA d σ w g := by sorry
