-- Prove2me | Theorems.hex_c1.hex_d2.Thm_Formalism_MainNotions_S_Pv_DegI_gap_near
-- name    : Formalism.MainNotions.S.Pv.DegI.gap_near
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:40.410024+00:00
-- url     : https://prove2.me/theorems/c1d26df7-2759-5ad1-9b53-e193e51578c2
-- title:
--   Deg I: gap near
-- statement:
--   The Deg I construction uses the gap near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MemLpFrobCoef.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MemLpFrobCoef.lean#L26-L38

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

theorem Formalism.MainNotions.S.Pv.DegI.gap_near {N : ℕ} {ε : Fin N → Bool} {lam ν : Fin N → ℝ} {G ρ : ℝ} (hG : GapAtLeast ε lam G)
    (hν : l1dist ν lam ≤ ρ) : GapAtLeast ε ν (G - 2 * ρ) := by sorry
