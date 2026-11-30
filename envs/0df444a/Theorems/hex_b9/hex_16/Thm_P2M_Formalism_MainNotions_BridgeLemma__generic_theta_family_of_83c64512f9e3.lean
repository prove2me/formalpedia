-- Prove2me | Theorems.hex_b9.hex_16.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_theta_family_of_83c64512f9e3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__generic_theta_family_of_83c64512f9e3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:00.4859+00:00
-- url     : https://prove2.me/theorems/b916290d-2767-518c-9c93-4520fd65dcc4
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  generic theta family of 83c64512f9e3: P2 M Formalism Main Notions Bridge Lemma  generic theta family of 83c64512f9e3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  generic theta family of 83c64512f9e3 construction uses the P2 M Formalism Main Notions Bridge Lemma  generic theta family of 83c64512f9e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L330-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L330-L335

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)

theorem P2M_Formalism_MainNotions_BridgeLemma__generic_theta_family_of_83c64512f9e3 (Cg cb Cu cT CT C0 A : ℝ) (h : GenericThetaWeakFamily Fm Cg cb Cu cT CT C0 A) :
    GenericThetaFamily Fm Cg cb Cu cT CT C0 A := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«generic_theta_family_of» := P2M_Formalism_MainNotions_BridgeLemma__generic_theta_family_of_83c64512f9e3
