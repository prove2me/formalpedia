-- Prove2me | Theorems.hex_aa.hex_53.Thm_UpperTheory_Gal_G3_pIsoPts
-- name    : UpperTheory.Gal.G3.pIsoPts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:50:12.983189+00:00
-- url     : https://prove2.me/theorems/aa53e949-b35b-5ae4-a9de-7ad956bde91b
-- title:
--   G3: p Iso Pts
-- statement:
--   The G3 construction uses the p Iso Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PIsoPts.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PIsoPts.lean#L45-L52

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.G3

theorem UpperTheory.Gal.G3.pIsoPts :
    IsoPts := by sorry
