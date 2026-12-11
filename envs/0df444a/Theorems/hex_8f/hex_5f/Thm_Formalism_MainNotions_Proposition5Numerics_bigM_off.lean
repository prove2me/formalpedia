-- Prove2me | Theorems.hex_8f.hex_5f.Thm_Formalism_MainNotions_Proposition5Numerics_bigM_off
-- name    : Formalism.MainNotions.Proposition5Numerics.bigM_off
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:05:04.512995+00:00
-- url     : https://prove2.me/theorems/8f5f520a-1a13-5315-b8bf-0c87cf7b12da
-- title:
--   Proposition5 Numerics: big M off
-- statement:
--   The Proposition5 Numerics construction uses the big M off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/HomCompRename.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/HomCompRename.lean#L105-L111

import Definitions.hex_37.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembAlgF
import Definitions.hex_55.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembLabF
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Definitions.hex_c2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_HomCompRename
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.Proposition5Numerics.bigM_off (htop : ∀ x : TL J nL r, posOf n' (posTL Fr x) ∈ Fr.TT)
    (rho : TL J nL r × Fin (r + K) → ℕ) (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ)
    (s : Fin n') (hs : s ∉ Set.range fun x : TL J nL r => posOf n' (posTL Fr x)) (c : Fin (m + 1)) :
    bigM Fr p hk nL rho bp bn (s, c) = 0 := by sorry
