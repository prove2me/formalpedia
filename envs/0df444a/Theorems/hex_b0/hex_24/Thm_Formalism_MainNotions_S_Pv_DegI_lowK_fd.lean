-- Prove2me | Theorems.hex_b0.hex_24.Thm_Formalism_MainNotions_S_Pv_DegI_lowK_fd
-- name    : Formalism.MainNotions.S.Pv.DegI.lowK_fd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:38:13.055437+00:00
-- url     : https://prove2.me/theorems/b02498c1-c354-5fb4-9b40-8e300da69ba8
-- title:
--   Deg I: low K fd
-- statement:
--   The Deg I construction uses the low K fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MemLpFrobCoef.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MemLpFrobCoef.lean#L47-L63

import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_48.hex_86.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyDegreeRatioOfL2Uniqueness
import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG]

theorem Formalism.MainNotions.S.Pv.DegI.lowK_fd (hlam : IsHCParam lam) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) {h : ℝ}
    (hgap : GapAtLeast ε lam h) (hth : Formalism.MainNotions.GapDS.thrDS ε < h) : FiniteDimensional ℂ (lowKSub ε lam σ) := by sorry
