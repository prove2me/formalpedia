-- Prove2me | Theorems.hex_64.hex_1d.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_lev_term
-- name    : Formalism.MainNotions.PairMembershipBlocks.T5.lev_term
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:33:32.360022+00:00
-- url     : https://prove2.me/theorems/641d5dfa-2aba-5470-8033-d4b55a2a9f13
-- title:
--   T5: lev term
-- statement:
--   The T5 construction uses the lev term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L128-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L128-L155

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.PairMembershipBlocks.T5.lev_term (hp : 0 < p) (base d b : TV n' (m + 1) →₀ ℕ) (hd : LowDiv Fr p hk nL d)
    (hd0 : ∀ x c, d (noVar Fr hk nL x c) = 0) (hb : LowDiv Fr p hk nL b) (hb0 : ∀ x a, b (plVar Fr hk nL x a) = 0)
    (hbase : ∀ x c, base (noVar Fr hk nL x c) < lowP Fr p x)
    (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ) (u v : KK O) :
    levImg Fr p hk nL rho dPl dNo (monomial (base + d) u * monomial b v) =
      if InLow Fr p hk nL rho base then
        tens (compD dPl (levP Fr p hk nL (monomial (base + d) u))) (compD dNo (levN Fr p hk nL (monomial b v)))
      else 0 := by sorry
