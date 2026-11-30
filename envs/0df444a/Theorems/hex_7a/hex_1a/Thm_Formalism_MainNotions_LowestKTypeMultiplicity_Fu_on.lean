-- Prove2me | Theorems.hex_7a.hex_1a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_on
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.Fu_on
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:01:18.909356+00:00
-- url     : https://prove2.me/theorems/7a1a7783-3d7d-5fba-8c51-94e475afb0f4
-- title:
--   Lowest KType Multiplicity: Fu on
-- statement:
--   The Lowest KType Multiplicity construction uses the Fu on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2065-L2069
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2065-L2069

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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} {σ : Mx k r → (H →L[ℂ] H)}

theorem Formalism.MainNotions.LowestKTypeMultiplicity.Fu_on (z : Fin (2 * r + k + 1) → ℂ) (B : H → Wp) (Φ : (Fin (r + 1) → ℝ) → ENNReal) (u : H) (x : Mt k r)
    (hx : Matrix.of x ∈ UH (Hpk k r)) :
    Fu σ z B Φ u x = Φ (fun a => lA k r z (Matrix.of x) a) * ENNReal.ofReal (‖B (σ (Matrix.of x) u)‖ ^ 2) := by sorry
