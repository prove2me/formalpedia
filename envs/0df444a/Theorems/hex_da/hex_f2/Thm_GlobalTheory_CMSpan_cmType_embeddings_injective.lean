-- Prove2me | Theorems.hex_da.hex_f2.Thm_GlobalTheory_CMSpan_cmType_embeddings_injective
-- name    : GlobalTheory.CMSpan.cmType_embeddings_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:51.115423+00:00
-- url     : https://prove2.me/theorems/daf25837-1afe-573c-a767-ae99beb551ef
-- title:
--   CMSpan: cm Type embeddings injective
-- statement:
--   The CMSpan construction uses the cm Type embeddings injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageSpansReal.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageSpansReal.lean#L35-L51

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_ae.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageSpansReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.CMSpan
open ComplexConjugate

theorem GlobalTheory.CMSpan.cmType_embeddings_injective {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type}
    (φ : I → E →+* ℂ) (hφ : IsCMType φ) :
    Function.Injective (Sum.elim φ (fun i => ComplexEmbedding.conjugate (φ i))) := by sorry
