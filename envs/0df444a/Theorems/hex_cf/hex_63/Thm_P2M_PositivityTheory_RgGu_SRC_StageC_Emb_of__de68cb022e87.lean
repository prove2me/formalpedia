-- Prove2me | Theorems.hex_cf.hex_63.Thm_P2M_PositivityTheory_RgGu_SRC_StageC_Emb_of__de68cb022e87
-- name    : P2M_PositivityTheory_RgGu_SRC_StageC_Emb_of__de68cb022e87
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:15.817688+00:00
-- url     : https://prove2.me/theorems/cf63da9a-0f49-51a2-9f2c-1ce04159cd42
-- title:
--   P2 M Positivity Theory Rg Gu SRC Stage C Emb of  de68cb022e87: P2 M Positivity Theory Rg Gu SRC Stage C Emb of  de68cb022e87
-- statement:
--   The P2 M Positivity Theory Rg Gu SRC Stage C Emb of  de68cb022e87 construction uses the P2 M Positivity Theory Rg Gu SRC Stage C Emb of  de68cb022e87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/StageC.lean#L89-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/StageC.lean#L89-L89

import Mathlib
import Definitions.hex_d6.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegRepOf
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
import Definitions.hex_44.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdMapInjective
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_StageC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel PositivityTheory.Pf1.SegRepC
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.SRC
open PositivityTheory.RgGu.SRC.StageC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {G V₁ V₂ V₃ : Type} [Group G] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃] {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ₃ : Representation ℂ G V₃}

theorem P2M_PositivityTheory_RgGu_SRC_StageC_Emb_of__de68cb022e87 (e : Nonempty (ρ₂.Equiv ρ₁)) : Emb ρ₁ ρ₂ := by sorry

alias «PositivityTheory».«RgGu».«SRC».«StageC».«Emb».«of'» := P2M_PositivityTheory_RgGu_SRC_StageC_Emb_of__de68cb022e87
