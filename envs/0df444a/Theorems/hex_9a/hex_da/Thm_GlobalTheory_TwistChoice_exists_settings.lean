-- Prove2me | Theorems.hex_9a.hex_da.Thm_GlobalTheory_TwistChoice_exists_settings
-- name    : GlobalTheory.TwistChoice.exists_settings
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:21.941704+00:00
-- url     : https://prove2.me/theorems/9ada7f60-8dee-5e8b-9b0f-d43756843bcf
-- title:
--   Twist Choice: exists settings
-- statement:
--   The Twist Choice construction uses the exists settings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L175-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L175-L209

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable (D : D7)
variable {D}

theorem GlobalTheory.TwistChoice.exists_settings (hG : IsGalois ℚ ↥D.LL0) (hc : TwCoverPair D) (i₀ : D.ntw.Tw) :
    ∃ (twI : D.what₂.places.Pl → D.ntw.Tw) (sd : D.what₂.places.Pl → Bool),
      (∀ w, TwistedAt D w → ReadsAt (twI w) (sd w) w ∧
        (D.what₂.places.conj w ≠ w → sd (D.what₂.places.conj w) = !sd w)) ∧
      ∀ w w', OverOnePair D w w' → twI w' = twI w := by sorry
