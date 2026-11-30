-- Prove2me | Theorems.hex_c8.hex_9f.Thm_GroundTheory_PAdicHodge_fontaineT_eq_of_forall_untilt
-- name    : GroundTheory.PAdicHodge.fontaineT_eq_of_forall_untilt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:50:08.56413+00:00
-- url     : https://prove2.me/theorems/c89f68a8-f276-580c-a93f-15bae5df5b24
-- title:
--   PAdic Hodge: fontaine T eq of forall untilt
-- statement:
--   The PAdic Hodge construction uses the fontaine T eq of forall untilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L260-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L260-L369

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.fontaineT_eq_of_forall_untilt {ε ε' : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hε' : PreTilt.untilt ε' = 1) (a : ℤ_[p])
    (h : ∀ N, PreTilt.untilt (φi^[N] ε') =
      PreTilt.untilt (φi^[N] ε) ^ (PadicInt.toZModPow N a).val) :
    fontaineT ε' hε' = algebraMap ℚ_[p] 𝔹 (a : ℚ_[p]) * fontaineT ε hε := by sorry
