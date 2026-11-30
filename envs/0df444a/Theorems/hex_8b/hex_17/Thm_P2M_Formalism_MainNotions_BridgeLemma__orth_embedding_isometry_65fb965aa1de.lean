-- Prove2me | Theorems.hex_8b.hex_17.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_isometry_65fb965aa1de
-- name    : P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_isometry_65fb965aa1de
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:30:12.121441+00:00
-- url     : https://prove2.me/theorems/8b172cad-0d94-5e87-8fdd-e0f1826db708
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  orth embedding isometry 65fb965aa1de: P2 M Formalism Main Notions Bridge Lemma  orth embedding isometry 65fb965aa1de
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  orth embedding isometry 65fb965aa1de construction uses the P2 M Formalism Main Notions Bridge Lemma  orth embedding isometry 65fb965aa1de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L16-L18

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_isometry_65fb965aa1de (x y : (D.sp.X 0).V) :
    (D.sp.Y 0).hT (D.sp.iXY 0 x) (D.sp.iXY 0 y) = (D.sp.X 0).hT x y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«orth_embedding_isometry» := P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_isometry_65fb965aa1de
