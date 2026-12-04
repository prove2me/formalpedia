-- Prove2me | Theorems.hex_7d.hex_ed.Thm_P2M_Formalism_L2_DIV_plc_prime__50b5d15c899c
-- name    : P2M_Formalism_L2_DIV_plc_prime__50b5d15c899c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:52:12.368154+00:00
-- url     : https://prove2.me/theorems/7ded2433-c9ff-5151-9eb2-9496ef6e0792
-- title:
--   P2 M Formalism L2 DIV plc prime  50b5d15c899c: P2 M Formalism L2 DIV plc prime  50b5d15c899c
-- statement:
--   The P2 M Formalism L2 DIV plc prime  50b5d15c899c construction uses the P2 M Formalism L2 DIV plc prime  50b5d15c899c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L270-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L270-L273

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K]

theorem P2M_Formalism_L2_DIV_plc_prime__50b5d15c899c (w : HeightOneSpectrum (𝓞 K)) : (Formalism.EigenvalueLevelCeiling.plc w).Prime := by sorry

alias «Formalism».«L2».«DIV».«plc_prime'» := P2M_Formalism_L2_DIV_plc_prime__50b5d15c899c
