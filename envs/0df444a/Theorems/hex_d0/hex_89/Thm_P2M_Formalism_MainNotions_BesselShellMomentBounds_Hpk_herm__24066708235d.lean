-- Prove2me | Theorems.hex_d0.hex_89.Thm_P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_herm__24066708235d
-- name    : P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_herm__24066708235d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:53:15.719859+00:00
-- url     : https://prove2.me/theorems/d089e36f-cd3a-5d7e-b1c2-3fdb593f6d5a
-- title:
--   P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk herm  24066708235d: P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk herm  24066708235d
-- statement:
--   The P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk herm  24066708235d construction uses the P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk herm  24066708235d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1744-L1745
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1744-L1745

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

theorem P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_herm__24066708235d (k r : ℕ) : (Hpk k r)ᴴ = Hpk k r := by sorry

alias «Formalism».«MainNotions».«BesselShellMomentBounds».«Hpk_herm'» := P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_herm__24066708235d
