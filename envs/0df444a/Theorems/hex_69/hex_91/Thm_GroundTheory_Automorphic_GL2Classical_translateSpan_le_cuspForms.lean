-- Prove2me | Theorems.hex_69.hex_91.Thm_GroundTheory_Automorphic_GL2Classical_translateSpan_le_cuspForms
-- name    : GroundTheory.Automorphic.GL2Classical.translateSpan_le_cuspForms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:54:06.206584+00:00
-- url     : https://prove2.me/theorems/69915b15-fa7d-5396-a768-fb0262acadfb
-- title:
--   GL2 Classical: translate Span le cusp Forms
-- statement:
--   The GL2 Classical construction uses the translate Span le cusp Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/TranslateSpanLeCuspForms.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/TranslateSpanLeCuspForms.lean#L23-L28

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_92.hex_84.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCommute
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Spherical
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.translateSpan_le_cuspForms (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    translateSpan (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ≤ cuspForms ℚ 2 := by sorry
