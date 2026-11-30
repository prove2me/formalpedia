-- Prove2me | Theorems.hex_9e.hex_a3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_orbit_cont
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.orbit_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:01:29.777366+00:00
-- url     : https://prove2.me/theorems/9ea3d02e-bba4-5b08-9800-f1d99992bd8a
-- title:
--   Lowest KType Multiplicity: orbit cont
-- statement:
--   The Lowest KType Multiplicity construction uses the orbit cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L433-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L433-L438

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx k r → (H →L[ℂ] H)}

theorem Formalism.MainNotions.LowestKTypeMultiplicity.orbit_cont (hσ : IsURepOn (UH (Hpk k r)) σ) {v : H} (hv : IsSmoothVec (k := k) (r := r) σ v)
    (D : List (Mx k r)) (hD : ∀ X ∈ D, InLieHpk k r X) :
    ContinuousOn (fun g => dsigW σ D (σ g v)) (UH (Hpk k r)) := by sorry
