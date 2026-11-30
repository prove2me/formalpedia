-- Prove2me | Theorems.hex_9e.hex_27.Thm_Formalism_MainNotions_BridgeLemma_cyclic_of_schur_relation
-- name    : Formalism.MainNotions.BridgeLemma.cyclic_of_schur_relation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:14:53.549483+00:00
-- url     : https://prove2.me/theorems/9e27d9b6-e916-4211-9ace-4876585b69e6
-- title:
--   Bridge Lemma: cyclic of schur relation
-- statement:
--   The Bridge Lemma construction uses the cyclic of schur relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L365-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L365-L381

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
variable {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]

theorem Formalism.MainNotions.BridgeLemma.cyclic_of_schur_relation [CompleteSpace H] (d : ℝ) (hd : 0 < d) (σ : G →* (H →L[ℂ] H)) (hS : SchurOrthogonalityRelation μ σ d) (w : H)
    (hw : ‖w‖ = 1) : (Submodule.span ℂ (Set.range fun g => σ g w)).topologicalClosure = ⊤ := by sorry
