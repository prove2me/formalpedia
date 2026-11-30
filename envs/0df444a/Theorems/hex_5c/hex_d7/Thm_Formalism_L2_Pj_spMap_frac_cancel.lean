-- Prove2me | Theorems.hex_5c.hex_d7.Thm_Formalism_L2_Pj_spMap_frac_cancel
-- name    : Formalism.L2.Pj.spMap_frac_cancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:30.754851+00:00
-- url     : https://prove2.me/theorems/5cd78503-60e7-404b-ae61-04fbeadad49a
-- title:
--   Pj: sp Map frac cancel
-- statement:
--   The Pj construction uses the sp Map frac cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L672-L680
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L672-L680

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S' S0 : Scheme.{0}} {G' : Over S'} [GrpObj G'] {G : Over S0} [GrpObj G] {f : S' ⟶ S0}
  {φ : G'.left ⟶ G.left}

theorem Formalism.L2.Pj.spMap_frac_cancel {V K A : Type} [CommRing V] [CommRing K] [Algebra V K] [IsFractionRing V K] [CommRing A]
    (g h : Sp A ⟶ Sp K) (e : g ≫ spMap (algebraMap V K) = h ≫ spMap (algebraMap V K)) : g = h := by sorry
