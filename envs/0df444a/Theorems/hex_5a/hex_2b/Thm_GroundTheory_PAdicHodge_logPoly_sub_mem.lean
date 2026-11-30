-- Prove2me | Theorems.hex_5a.hex_2b.Thm_GroundTheory_PAdicHodge_logPoly_sub_mem
-- name    : GroundTheory.PAdicHodge.logPoly_sub_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:41.864916+00:00
-- url     : https://prove2.me/theorems/5a2b8bd6-f782-502e-a1e4-1bb6248c07b6
-- title:
--   PAdic Hodge: log Poly sub mem
-- statement:
--   The PAdic Hodge construction uses the log Poly sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L23-L30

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

theorem GroundTheory.PAdicHodge.logPoly_sub_mem (k : ℕ) {z w : R} {J : Ideal R} (h : z - w ∈ J) :
    logPoly k z - logPoly k w ∈ J := by sorry
