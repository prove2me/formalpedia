-- Prove2me | Theorems.hex_56.hex_df.Thm_GroundTheory_PAdicHodge_factorial_mul_logOnePlus_sub_logPoly_mem
-- name    : GroundTheory.PAdicHodge.factorial_mul_logOnePlus_sub_logPoly_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:54:49.151236+00:00
-- url     : https://prove2.me/theorems/56df7a2f-3d58-45e0-8712-9c00c2e757c8
-- title:
--   PAdic Hodge: factorial mul log One Plus sub log Poly mem
-- statement:
--   The PAdic Hodge construction uses the factorial mul log One Plus sub log Poly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L34-L51

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {R : Type*} [CommRing R]
variable {B : Type*} [CommRing B] [Algebra ℚ B] {I : Ideal B} [IsAdicComplete I B]

theorem GroundTheory.PAdicHodge.factorial_mul_logOnePlus_sub_logPoly_mem {z : B} (hz : z ∈ I) (k : ℕ) :
    (k.factorial : B) * logOnePlus I z hz - logPoly k z ∈ I ^ k := by sorry
