-- Prove2me | Theorems.hex_da.hex_bd.Thm_P2M_GlobalTheory_WeilL2Words_mul_arch1__4e1352800769
-- name    : P2M_GlobalTheory_WeilL2Words_mul_arch1__4e1352800769
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:40:37.696491+00:00
-- url     : https://prove2.me/theorems/dabd1ebf-45fd-579c-89fe-8d928fc02c5b
-- title:
--   P2 M Global Theory Weil L2 Words mul arch1  4e1352800769: P2 M Global Theory Weil L2 Words mul arch1  4e1352800769
-- statement:
--   The P2 M Global Theory Weil L2 Words mul arch1  4e1352800769 construction uses the P2 M Global Theory Weil L2 Words mul arch1  4e1352800769 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchDerivativeKeepsSumsFixedFiniteParts.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchDerivativeKeepsSumsFixedFiniteParts.lean#L24-L29

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_70.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchDerivativeKeepsSumsFixedFiniteParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.WeilL2Words
open NumberField IsDedekindDomain

theorem P2M_GlobalTheory_WeilL2Words_mul_arch1__4e1352800769 (F : Type) [Field F] [NumberField F] (a : AdeleRing (𝓞 F) F) (z : mixedEmbedding.mixedSpace F) :
    a * arch1 F z = arch1 F (InfiniteAdeleRing.ringEquiv_mixedSpace F a.1 * z) := by sorry

alias «GlobalTheory».«WeilL2Words».«mul_arch1'» := P2M_GlobalTheory_WeilL2Words_mul_arch1__4e1352800769
