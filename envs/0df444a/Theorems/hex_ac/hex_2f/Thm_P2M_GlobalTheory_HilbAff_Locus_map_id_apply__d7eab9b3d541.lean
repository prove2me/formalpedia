-- Prove2me | Theorems.hex_ac.hex_2f.Thm_P2M_GlobalTheory_HilbAff_Locus_map_id_apply__d7eab9b3d541
-- name    : P2M_GlobalTheory_HilbAff_Locus_map_id_apply__d7eab9b3d541
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:59:42.606148+00:00
-- url     : https://prove2.me/theorems/ac2f05a5-cafb-5f19-8cf8-91c2374e37d8
-- title:
--   P2 M Global Theory Hilb Aff Locus map id apply  d7eab9b3d541: P2 M Global Theory Hilb Aff Locus map id apply  d7eab9b3d541
-- statement:
--   The P2 M Global Theory Hilb Aff Locus map id apply  d7eab9b3d541 construction uses the P2 M Global Theory Hilb Aff Locus map id apply  d7eab9b3d541 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenAffineHilbertChartBasicLocus.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenAffineHilbertChartBasicLocus.lean#L96-L98

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_6a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeModuleComplementSupportCompact
import Definitions.hex_0d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalkStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushoutStatement
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlatStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenAffineHilbertChartBasicLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff GlobalTheory.HilbAff.Locus
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r N : ℕ}

theorem P2M_GlobalTheory_HilbAff_Locus_map_id_apply__d7eab9b3d541 {T : Scheme.{0}} (y : (functor A B r).obj (op T)) :
    (functor A B r).map (𝟙 T).op y = y := by sorry

alias «GlobalTheory».«HilbAff».«Locus».«map_id_apply'» := P2M_GlobalTheory_HilbAff_Locus_map_id_apply__d7eab9b3d541
