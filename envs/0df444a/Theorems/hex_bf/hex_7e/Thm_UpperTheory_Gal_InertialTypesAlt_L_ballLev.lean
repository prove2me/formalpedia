-- Prove2me | Theorems.hex_bf.hex_7e.Thm_UpperTheory_Gal_InertialTypesAlt_L_ballLev
-- name    : UpperTheory.Gal.InertialTypesAlt.L.ballLev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T03:29:51.361609+00:00
-- url     : https://prove2.me/theorems/bf7e2842-ee26-5684-8d81-d4855ca80eec
-- title:
--   L: ball Lev
-- statement:
--   The L construction uses the ball Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/BallLev.lean#L241-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/BallLev.lean#L241-L289

import Mathlib
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SmallRadAlt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_BallSub
import Definitions.hex_32.hex_31.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractB
import Definitions.hex_9f.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_BallLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SplitWeil UpperTheory.ConvolutionTheory.Loc UpperTheory.Gal.Join
open GlobalTheory.SmGL hiding iwahori

theorem UpperTheory.Gal.InertialTypesAlt.L.ballLev :
    UpperTheory.Gal.InertialTypesAlt.L.BallLev := by sorry
