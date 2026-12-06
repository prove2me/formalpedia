-- Prove2me | Theorems.hex_5d.hex_cc.Thm_GlobalTheory_InertDblGen_inlD_mem_closure
-- name    : GlobalTheory.InertDblGen.inlD_mem_closure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:48:42.537186+00:00
-- url     : https://prove2.me/theorems/5dccf6a0-2819-5dce-a344-15e8a18524c7
-- title:
--   Inert Dbl Gen: inl D mem closure
-- statement:
--   The Inert Dbl Gen construction uses the inl D mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceDoubledFirstFactorMemSiegelClosure.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceDoubledFirstFactorMemSiegelClosure.lean#L12-L26

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_e0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlaceStatement
import Definitions.hex_67.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerTwoFactorDecompositionStatement
import Definitions.hex_70.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceDoubledFirstFactorMemSiegelClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertDblGen

theorem GlobalTheory.InertDblGen.inlD_mem_closure : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.W v, GlobalTheory.InertDbl.inlD σ G.W k ∈ Subgroup.closure (GlobalTheory.InertDbl.ParD σ G.W v ∪ GlobalTheory.InertDbl.NabD σ G.W v) := by sorry
