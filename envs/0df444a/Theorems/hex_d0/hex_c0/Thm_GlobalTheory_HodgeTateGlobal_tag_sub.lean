-- Prove2me | Theorems.hex_d0.hex_c0.Thm_GlobalTheory_HodgeTateGlobal_tag_sub
-- name    : GlobalTheory.HodgeTateGlobal.tag_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:29:05.184478+00:00
-- url     : https://prove2.me/theorems/d0c0343a-27b9-52d2-9f4d-457cf548e606
-- title:
--   Hodge Tate Global: tag sub
-- statement:
--   The Hodge Tate Global construction uses the tag sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L125-L135

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7} {N : ℕ}

theorem GlobalTheory.HodgeTateGlobal.tag_sub (τ : D.what₂.Tau) (k : ℕ) (G : MvPolynomial (Vm D.what₂.Tau N) ℚ) :
    (tagDR D.what₂.Tau N (C ((Nat.factorial k : ℝ)⁻¹) * pk D N τ k) -
      tagHT D.what₂.Tau N (C ((Nat.factorial k : ℝ)⁻¹) * pk D N τ k)) * toR G =
    (Nat.factorial k : ℝ)⁻¹ • ∑ i, dRt D.what₂.Tau N (τ, i) * toR (divDiff k (τ, i) * G) := by sorry
