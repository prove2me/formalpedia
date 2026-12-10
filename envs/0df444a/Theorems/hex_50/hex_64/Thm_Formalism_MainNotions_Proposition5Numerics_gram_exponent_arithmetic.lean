-- Prove2me | Theorems.hex_50.hex_64.Thm_Formalism_MainNotions_Proposition5Numerics_gram_exponent_arithmetic
-- name    : Formalism.MainNotions.Proposition5Numerics.gram_exponent_arithmetic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:34:42.810486+00:00
-- url     : https://prove2.me/theorems/50648e49-5c44-5cd4-8654-84717b8db82e
-- title:
--   Proposition5 Numerics: gram exponent arithmetic
-- statement:
--   The Proposition5 Numerics construction uses the gram exponent arithmetic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L11-L15

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.Proposition5Numerics.gram_exponent_arithmetic (VC VP VN VU M0 T n1 nn Dno Dn q1 q2 q3 c2 : ℝ) (h1 : q3 ≤ q2 + VP / 2) (h2 : q2 + c2 = q1)
    (h3 : c2 = VU / 2) (h4 : q1 ≤ VN / 2) (h5 : M0 = VC + VP + VN) (h6 : M0 ≤ T)
    (h7 : Dno + (n1 - VP) / 2 + (nn - VN) / 2 ≤ Dn) :
    VC + (nn / 2 + Dno - VU / 2) + VU + q3 ≤ T - n1 / 2 + Dn := by sorry
