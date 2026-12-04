-- Prove2me | Theorems.hex_67.hex_42.Thm_GlobalTheory_InertIwasawa_hform_mulVec
-- name    : GlobalTheory.InertIwasawa.hform_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:31:26.117996+00:00
-- url     : https://prove2.me/theorems/674298ba-5bd1-5a9f-97ce-c43e602f8a07
-- title:
--   Inert Iwasawa: hform mul Vec
-- statement:
--   The Inert Iwasawa construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L181-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L181-L188

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_1a.hex_24.Thm_GlobalTheory_LFun_InertChart_hform_mulVec
import Theorems.hex_38.hex_87.Thm_GlobalTheory_Mem_ClassFinite_hform_mulVec
import Theorems.hex_81.hex_01.Thm_GlobalTheory_Member_RatElt_hform_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertIwasawa
open Matrix Formalism.UG GlobalTheory.Doubling
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable {A : Type} [CommRing A]
variable (e : n ⊕ n ≃ ι)
omit [DecidableEq n]

theorem GlobalTheory.InertIwasawa.hform_mulVec (σ : A →+* A) (M a : Matrix n n A) (x y : n → A) :
    hform σ M (a *ᵥ x) (a *ᵥ y) = (σ ∘ x) ⬝ᵥ ((cT σ a * M * a) *ᵥ y) := by sorry
