-- Prove2me | Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_BesselShellMomentBounds_Emom_eq
-- name    : Formalism.MainNotions.BesselShellMomentBounds.Emom_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:10.921073+00:00
-- url     : https://prove2.me/theorems/c57a4aed-a1c5-5edc-9249-4c351625280a
-- title:
--   Bessel Shell Moment Bounds: Emom eq
-- statement:
--   The Bessel Shell Moment Bounds construction uses the Emom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2163-L2182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2163-L2182

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.Emom_eq {k r : ℕ} (L : LocBessel k r) (Bf : L.Hs → L.Wp) (νq : Measure (Mt k r)) (w : L.Hs) (hw : w ≠ 0)
    (hconc : νq {x | Matrix.of x ∉ UH (Hpk k r)} = 0)
    (hPm : AEMeasurable (fun x : Mt k r => (‖Bf (L.σ (Matrix.of x) w)‖₊ : ENNReal)) νq)
    (X : Mx k r → ENNReal) (X' : Mt k r → ENNReal) (hX' : Measurable X')
    (hXX : ∀ x : Mt k r, Matrix.of x ∈ UH (Hpk k r) → X (Matrix.of x) = X' x) :
    Emom L Bf νq w X = ∫⁻ x, X' x ∂(muE L Bf νq w) := by sorry
