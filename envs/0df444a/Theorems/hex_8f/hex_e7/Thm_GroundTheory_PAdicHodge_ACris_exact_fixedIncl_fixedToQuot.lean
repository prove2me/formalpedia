-- Prove2me | Theorems.hex_8f.hex_e7.Thm_GroundTheory_PAdicHodge_ACris_exact_fixedIncl_fixedToQuot
-- name    : GroundTheory.PAdicHodge.ACris.exact_fixedIncl_fixedToQuot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:22:19.98249+00:00
-- url     : https://prove2.me/theorems/8fe7a984-53b4-53c9-a43d-0d13e5074cfd
-- title:
--   ACris: exact fixed Incl fixed To Quot
-- statement:
--   The ACris construction uses the exact fixed Incl fixed To Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeq.lean#L60-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeq.lean#L60-L79

import Mathlib
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_fc.hex_94.Def_GroundTheory_PAdicHodge_FundamentalSeq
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable (k : Type*) {B : Type*} (D E : Type*) [Field k] [CommRing B] [Algebra k B] [CommRing D]
  [CommRing E] [Algebra k D] [Algebra D E] [Algebra k E] [IsScalarTower k D E]
variable {k D E}

theorem GroundTheory.PAdicHodge.ACris.exact_fixedIncl_fixedToQuot [Nontrivial B] (φ : B →+* B)
    (hφ : ∀ q : k, φ (algebraMap k B q) = algebraMap k B q) (ι : B →+* E)
    (hι : ∀ q : k, ι (algebraMap k B q) = algebraMap k E q)
    (hker : ∀ x : B, φ x = x → (ι x ∈ (algebraMap D E).range ↔ ∃ q : k, x = algebraMap k B q))
    (hsurj : ∀ z : E, ∃ x : B, φ x = x ∧ ι x - z ∈ (algebraMap D E).range) :
    Function.Injective (fixedIncl φ hφ) ∧
      Function.Exact (fixedIncl φ hφ) (fixedToQuot D φ hφ ι hι) ∧
      Function.Surjective (fixedToQuot D φ hφ ι hι) := by sorry
