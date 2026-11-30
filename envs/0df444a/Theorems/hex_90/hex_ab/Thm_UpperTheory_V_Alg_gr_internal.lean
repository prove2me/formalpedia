-- Prove2me | Theorems.hex_90.hex_ab.Thm_UpperTheory_V_Alg_gr_internal
-- name    : UpperTheory.V.Alg.gr_internal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:27:07.4165+00:00
-- url     : https://prove2.me/theorems/90abceac-500a-55c5-8264-bfa281708cd2
-- title:
--   Alg: gr internal
-- statement:
--   The Alg construction uses the gr internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GrInternal.lean#L5-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GrInternal.lean#L5-L93

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_76.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrInternal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.gr_internal :
    ∀ (O X R : Type) [CommRing O] [AddCommGroup X] [DecidableEq X] [CommRing R] [Algebra O R] (W : WPres O X R), DirectSum.IsInternal W.gr := by sorry
