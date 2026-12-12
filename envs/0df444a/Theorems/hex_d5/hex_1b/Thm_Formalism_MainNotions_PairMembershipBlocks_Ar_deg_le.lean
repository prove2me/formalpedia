-- Prove2me | Theorems.hex_d5.hex_1b.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_deg_le
-- name    : Formalism.MainNotions.PairMembershipBlocks.Ar.deg_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:54:03.483976+00:00
-- url     : https://prove2.me/theorems/d51b8312-d81c-5047-a4d6-bc2314705bc5
-- title:
--   Ar: deg le
-- statement:
--   The Ar construction uses the deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/OldestFar.lean#L210-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/OldestFar.lean#L210-L255

import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Ar
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.PairMembershipBlocks.Ar.deg_le (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card)
    (d : Fin n' → ℕ) (l : Fin n' × Fin (r + K) →₀ ℕ) (hl : IsLabel p Fr l) (ga : TV n' (m + 1) →₀ ℕ)
    (hga : PlaneEven r ga) (dPl dNo : TL J nL r → ℕ) (rho : TL J nL r × Fin (r + K) → ℕ)
    (hb : BlockDeg Fr p nL (fun t => d t + topDeg ga t) rho dPl dNo)
    (hlow : InLow Fr p hk nL rho (l.mapDomain (castV hk) + ga)) (x : TL J nL r) :
    lowP Fr p x * (dPl x - multideg (plMon Fr p hk nL (l.mapDomain (castV hk) + ga)) x) ≤
      d (posOf n' (posTL Fr x)) := by sorry
