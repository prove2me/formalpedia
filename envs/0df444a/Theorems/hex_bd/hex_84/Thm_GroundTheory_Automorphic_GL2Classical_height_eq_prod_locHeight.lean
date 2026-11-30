-- Prove2me | Theorems.hex_bd.hex_84.Thm_GroundTheory_Automorphic_GL2Classical_height_eq_prod_locHeight
-- name    : GroundTheory.Automorphic.GL2Classical.height_eq_prod_locHeight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:49:32.091681+00:00
-- url     : https://prove2.me/theorems/bd846499-0082-52e4-acdd-cffd3ef6c1c4
-- title:
--   GL2 Classical: height eq prod loc Height
-- statement:
--   The GL2 Classical construction uses the height eq prod loc Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L23-L26

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GL2Classical.height_eq_prod_locHeight (g : AdelicGLn.AdelicGL K n) :
    AutomorphicForm.height g = (∏ w : InfinitePlace K, locHeight (infAt w g) ^ w.mult) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), locHeight (finAt v g) := by sorry
