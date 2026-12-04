-- Prove2me | Theorems.hex_a4.hex_9b.Thm_GlobalTheory_InertIwasawa_mulVec_mem_iff
-- name    : GlobalTheory.InertIwasawa.mulVec_mem_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:32:36.436994+00:00
-- url     : https://prove2.me/theorems/a49b54bd-720c-59ba-bf2e-064588628a6b
-- title:
--   Inert Iwasawa: mul Vec mem iff
-- statement:
--   The Inert Iwasawa construction uses the mul Vec mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L172-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L172-L178

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
omit [Fintype n] [DecidableEq n]

theorem GlobalTheory.InertIwasawa.mulVec_mem_iff (O : Subring A) (k : GL ι O) (y : ι → A) :
    (∀ i, y i ∈ O) ↔ ∀ i, (k.1.map O.subtype *ᵥ y) i ∈ O := by sorry
