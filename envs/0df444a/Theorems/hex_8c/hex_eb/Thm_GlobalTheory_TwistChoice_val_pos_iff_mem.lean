-- Prove2me | Theorems.hex_8c.hex_eb.Thm_GlobalTheory_TwistChoice_val_pos_iff_mem
-- name    : GlobalTheory.TwistChoice.val_pos_iff_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:54:36.809158+00:00
-- url     : https://prove2.me/theorems/8ceb98ad-4434-5242-912d-a5af73860594
-- title:
--   Twist Choice: val pos iff mem
-- statement:
--   The Twist Choice construction uses the val pos iff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L33-L37

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.TwistChoice.val_pos_iff_mem (w : D.what₂.places.Pl) (x : 𝓞 ↥D.LL0) :
    0 < D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL) ↔
      algebraMap (𝓞 ↥D.LL0) (𝓞 D.what₂.LL) x ∈ (D.plEq w).asIdeal := by sorry
