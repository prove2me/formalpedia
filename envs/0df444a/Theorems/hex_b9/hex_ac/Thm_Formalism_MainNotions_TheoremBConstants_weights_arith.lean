-- Prove2me | Theorems.hex_b9.hex_ac.Thm_Formalism_MainNotions_TheoremBConstants_weights_arith
-- name    : Formalism.MainNotions.TheoremBConstants.weights_arith
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:39.121062+00:00
-- url     : https://prove2.me/theorems/b9ac498e-3817-5c80-9d39-635b7ae5ce27
-- title:
--   Theorem BConstants: weights arith
-- statement:
--   The Theorem BConstants construction uses the weights arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L601-L621
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L601-L621

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
variable (D : D7)

theorem Formalism.MainNotions.TheoremBConstants.weights_arith (Pi0 Ph0 w Wp : ℝ) (A P : ℕ) (hPi1 : 1 ≤ Pi0) (hPh1 : 1 ≤ Ph0) (hw0 : 0 ≤ w)
    (hw : w ≤ Pi0 ^ 2) (hW0 : 0 ≤ Wp) (hWp : Wp ≤ (Ph0 * Pi0) ^ P) :
    w ^ 2 * Ph0 ^ A * Wp ≤ (Pi0 ^ (2 + P) * Ph0 ^ ((A + 1) / 2 + P)) ^ 2 := by sorry
