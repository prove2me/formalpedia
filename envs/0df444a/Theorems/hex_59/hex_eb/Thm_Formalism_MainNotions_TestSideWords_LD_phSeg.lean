-- Prove2me | Theorems.hex_59.hex_eb.Thm_Formalism_MainNotions_TestSideWords_LD_phSeg
-- name    : Formalism.MainNotions.TestSideWords.LD_phSeg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:18:07.004603+00:00
-- url     : https://prove2.me/theorems/59eba688-9b60-5a1a-8434-912f47a035c1
-- title:
--   Test Side Words: LD ph Seg
-- statement:
--   The Test Side Words construction uses the LD ph Seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L122-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L122-L141

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.PlaneGramData Formalism.MainNotions.Pf14
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.TestSideWords.LD_phSeg (hG : GeoOK Fr p nL) {O : Type} [CommRing O] (j : ℕ) (hj : j < Fr.J) (x : SegRing O r K)
    (hx : x ∈ MvPolynomial.supported O {v : ℤ × Fin (r + K) | v.1 ∈ Fr.letters (j : ℤ)}) :
    LD Fr p hk nL (rename (castV hk) (phSeg O K p Fr (j : ℤ) x)) := by sorry
