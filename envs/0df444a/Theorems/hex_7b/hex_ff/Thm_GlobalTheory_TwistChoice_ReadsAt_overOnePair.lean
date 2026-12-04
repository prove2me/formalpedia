-- Prove2me | Theorems.hex_7b.hex_ff.Thm_GlobalTheory_TwistChoice_ReadsAt_overOnePair
-- name    : GlobalTheory.TwistChoice.ReadsAt.overOnePair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:48:23.902841+00:00
-- url     : https://prove2.me/theorems/7bff6f76-e427-5a11-ae05-fea7df6cc6db
-- title:
--   Reads At: over One Pair
-- statement:
--   The Reads At construction uses the over One Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L129-L135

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

theorem GlobalTheory.TwistChoice.ReadsAt.overOnePair (hG : IsGalois ℚ ↥D.LL0) {i : D.ntw.Tw} {b b' : Bool} {w w' : D.what₂.places.Pl}
    (h : ReadsAt i b w) (h' : ReadsAt i b' w') : OverOnePair D w w' := by sorry
