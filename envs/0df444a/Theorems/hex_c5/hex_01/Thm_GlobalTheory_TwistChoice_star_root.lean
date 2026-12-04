-- Prove2me | Theorems.hex_c5.hex_01.Thm_GlobalTheory_TwistChoice_star_root
-- name    : GlobalTheory.TwistChoice.star_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:41:22.373755+00:00
-- url     : https://prove2.me/theorems/c5011415-b0bb-5655-8e28-3f2a13834acf
-- title:
--   Twist Choice: star root
-- statement:
--   The Twist Choice construction uses the star root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L296-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L296-L301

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
attribute [instance] Reading.cr Reading.dom Reading.dvr Reading.alg

theorem GlobalTheory.TwistChoice.star_root {x : (D.what₂.LL)ˣ} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) :
    star (x : D.what₂.LL) = ((x⁻¹ : (D.what₂.LL)ˣ) : D.what₂.LL) := by sorry
