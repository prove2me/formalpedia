-- Prove2me | Theorems.hex_65.hex_01.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_div_B
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.div_B
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:49:13.997381+00:00
-- url     : https://prove2.me/theorems/65011e21-4b47-5079-83b8-1ffa3fa9fb11
-- title:
--   Tr: div B
-- statement:
--   The Tr construction uses the div B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L184-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L184-L193

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
  (c0 : Fin (r + K))
include hx0

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.div_B (rho : TL J nL r × Fin (r + K) → ℕ) (mo : TV n' (m + 1) →₀ ℕ)
    (h : rho (x0, c0) + 1 = lowP Fr p x0) (hL : InLow Fr p hk nL rho mo) (x : TL J nL r) (c : Fin (r + K)) :
    (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1 : TV n' (m + 1) →₀ ℕ) (aVar Fr hk nL x c) / lowP Fr p x =
      mo (aVar Fr hk nL x c) / lowP Fr p x + if (x, c) = (x0, c0) then 1 else 0 := by sorry
