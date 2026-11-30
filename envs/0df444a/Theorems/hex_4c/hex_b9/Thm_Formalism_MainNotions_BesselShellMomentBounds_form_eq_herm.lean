-- Prove2me | Theorems.hex_4c.hex_b9.Thm_Formalism_MainNotions_BesselShellMomentBounds_form_eq_herm
-- name    : Formalism.MainNotions.BesselShellMomentBounds.form_eq_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:54:44.905191+00:00
-- url     : https://prove2.me/theorems/4cb9b93f-8892-5d09-ba61-e5d845b9d35b
-- title:
--   Bessel Shell Moment Bounds: form eq herm
-- statement:
--   The Bessel Shell Moment Bounds construction uses the form eq herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1757-L1760
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1757-L1760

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
variable {k r : ℕ}
local notation "NN" => 2 * r + k + 1

theorem Formalism.MainNotions.BesselShellMomentBounds.form_eq_herm (k r : ℕ) (u v : Fin (2 * r + k + 1) → ℂ) :
    Formalism.HermitianLatticeCounting.ExpansionTerms.majorantHermitianForm (thetaH k r) (WithLp.toLp 2 u) (WithLp.toLp 2 v) = herm (Hpk k r) u v := by sorry
