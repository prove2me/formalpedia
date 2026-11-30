-- Prove2me | Theorems.hex_da.hex_fb.Thm_GlobalTheory_HighestPolynomial_mem_UJset_allPos
-- name    : GlobalTheory.HighestPolynomial.mem_UJset_allPos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:00:57.597156+00:00
-- url     : https://prove2.me/theorems/dafb8983-95b6-5821-9c74-936d0aaa7c19
-- title:
--   Highest Polynomial: mem UJset all Pos
-- statement:
--   The Highest Polynomial construction uses the mem UJset all Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryGroupIntertwinerOfHighestWeightPoly.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryGroupIntertwinerOfHighestWeightPoly.lean#L67-L70

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_59.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerIrreducibleUnitaryHighestWeightStatement
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryGroupIntertwinerOfHighestWeightPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HighestPolynomial
open MvPolynomial ReciprocityTheory.PGsh

theorem GlobalTheory.HighestPolynomial.mem_UJset_allPos {k : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ UJset (allPos k)) : gᴴ * g = 1 := by sorry
