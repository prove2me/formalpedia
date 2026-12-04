-- Prove2me | Theorems.hex_61.hex_ec.Thm_UpperTheory_Gal_G3_pAlgSplit
-- name    : UpperTheory.Gal.G3.pAlgSplit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:50:43.981794+00:00
-- url     : https://prove2.me/theorems/61ec69e4-cb88-516c-ad2e-a45fc46ec538
-- title:
--   G3: p Alg Split
-- statement:
--   The G3 construction uses the p Alg Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PAlgSplit.lean#L40-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PAlgSplit.lean#L40-L83

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_a3.hex_88.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsEvaluation
import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TensorHomExt
import Definitions.hex_2a.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PAlgSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (FEt Cover gen piece IsHEig)
universe u v
open UpperTheory.Gal.G3.AlgebraSplitting

theorem UpperTheory.Gal.G3.pAlgSplit :
    AlgIsoPts → AlgSplit := by sorry
