-- Prove2me | Theorems.hex_99.hex_4e.Thm_GlobalTheory_SkewFrameInert_hE_smul_transpose
-- name    : GlobalTheory.SkewFrameInert.hE_smul_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:20.565784+00:00
-- url     : https://prove2.me/theorems/994e8f6d-27a6-5318-8e97-3c51e3fa50aa
-- title:
--   Skew Frame Inert: h E smul transpose
-- statement:
--   The Skew Frame Inert construction uses the h E smul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInertPlaceSeesawWScalarFrame.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInertPlaceSeesawWScalarFrame.lean#L82-L88

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSig
import Definitions.hex_45.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceSeesawWScalarFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.InertCoord
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SkewFrameInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.SkewFrameInert.hE_smul_transpose (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (c : E) (x y : Fin n → E) :
    hE σ (c • Jᵀ) x y = c * form σ J y x := by sorry
