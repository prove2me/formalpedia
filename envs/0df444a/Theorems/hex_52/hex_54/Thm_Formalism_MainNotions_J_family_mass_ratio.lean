-- Prove2me | Theorems.hex_52.hex_54.Thm_Formalism_MainNotions_J_family_mass_ratio
-- name    : Formalism.MainNotions.J.family_mass_ratio
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:13.573133+00:00
-- url     : https://prove2.me/theorems/525417fb-f500-5657-8bf8-c1ba5afa1ebb
-- title:
--   J: family mass ratio
-- statement:
--   The J construction uses the family mass ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLe.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLe.lean#L18-L20

import Mathlib
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.J.family_mass_ratio {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : ∀ x (i : Fm.Ix x), StandardLattice.MassRatio₂ (Fm.D x i)) :
    LocalBesselAndTopKernel.SecondSizeStatement Fm := by sorry
