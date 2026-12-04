-- Prove2me | Theorems.hex_cf.hex_f1.Thm_GlobalTheory_TwistChoice_exists_orbitRep
-- name    : GlobalTheory.TwistChoice.exists_orbitRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:56:22.034405+00:00
-- url     : https://prove2.me/theorems/cff17c51-d0d0-5dfb-8236-ed9d43067028
-- title:
--   Twist Choice: exists orbit Rep
-- statement:
--   The Twist Choice construction uses the exists orbit Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L169-L173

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

theorem GlobalTheory.TwistChoice.exists_orbitRep : ∃ o : D.what₂.places.Pl → D.what₂.places.Pl,
    ∀ w, (o w = w ∨ o w = D.what₂.places.conj w) ∧ o (D.what₂.places.conj w) = o w := by sorry
