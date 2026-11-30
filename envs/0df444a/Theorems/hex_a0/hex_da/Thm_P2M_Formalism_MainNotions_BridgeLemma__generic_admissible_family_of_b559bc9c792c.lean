-- Prove2me | Theorems.hex_a0.hex_da.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_family_of_b559bc9c792c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_family_of_b559bc9c792c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:59.321134+00:00
-- url     : https://prove2.me/theorems/a0da8f69-83fa-56a8-884f-94ff87fb2501
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  generic admissible family of b559bc9c792c: P2 M Formalism Main Notions Bridge Lemma  generic admissible family of b559bc9c792c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  generic admissible family of b559bc9c792c construction uses the P2 M Formalism Main Notions Bridge Lemma  generic admissible family of b559bc9c792c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L360-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L360-L365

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

theorem P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_family_of_b559bc9c792c (hCl : 1 ≤ sCl Fm) (Cg cb Cu cT CT C0 A : ℝ)
    (hE : ∀ x (i : Fm.Ix x) u u', SameTermEquivalence (Fm.D x i) u u')
    (h23 : PositionCountFamilyGeneric Fm Cg cb Cu cT CT C0 A) (hS : SublatticeMeanFamily Fm Cg cb Cu cT CT C0 A)
    (hG : GenericThetaWeakFamily Fm Cg cb Cu cT CT C0 A) : VanishingOnXAndXPlusMass.adm7F Fm Cg cb Cu cT CT C0 A := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«generic_admissible_family_of» := P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_family_of_b559bc9c792c
