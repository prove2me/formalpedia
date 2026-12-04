-- Prove2me | Theorems.hex_9a.hex_d3.Thm_GlobalTheory_CuspCharRep_res_one_one_eq
-- name    : GlobalTheory.CuspCharRep.res_one_one_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:04:49.977975+00:00
-- url     : https://prove2.me/theorems/9ad37ba3-cd92-51a9-8af9-f58966db41c1
-- title:
--   Cusp Char Rep: res one one eq
-- statement:
--   The Cusp Char Rep construction uses the res one one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalCharacterIffIsCuspidalGLnFiniteField.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalCharacterIffIsCuspidalGLnFiniteField.lean#L64-L72

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_75.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteField
import Theorems.hex_e9.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Herm_had

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CuspCharRep
open Formalism.IrreducibleCountingLemmas.TYPES GlobalTheory.GLq GlobalTheory.FiniteGL
variable {g : ℕ} [Fact g.Prime]
open scoped Classical

theorem GlobalTheory.CuspCharRep.res_one_one_eq {d a : ℕ} (had : a ≤ d) (χ : Gn g d → ℂ) :
    res a (d - a) χ 1 1 =
      ((g : ℂ) ^ (a * (d - a)))⁻¹ * ∑ u : unipRadical (ZMod g) (twoBlocks d a), χ u := by sorry
