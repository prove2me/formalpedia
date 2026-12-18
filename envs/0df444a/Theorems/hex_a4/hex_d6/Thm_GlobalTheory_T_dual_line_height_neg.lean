-- Prove2me | Theorems.hex_a4.hex_d6.Thm_GlobalTheory_T_dual_line_height_neg
-- name    : GlobalTheory.T.dual_line_height_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:46:52.323247+00:00
-- url     : https://prove2.me/theorems/a4d6dfcd-56f6-5d21-82f0-914ed4ede29a
-- title:
--   T: dual line height neg
-- statement:
--   The T construction uses the dual line height neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L131-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L131-L131

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbols
import Definitions.hex_5d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaRationalFunction
import Definitions.hex_fe.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightSupportFinite
import Definitions.hex_ad.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLineHeightNeg
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O

theorem GlobalTheory.T.dual_line_height_neg : ∀ (D : D7) (O : Setup D), O.Core → ∀ (c : O.s.Comp) (z : (O.var c).X), IsClosed ({z} : Set (O.var c).X) → ∀ (τ : D.host.E →+* ℂ) (m : ℕ), m < O.S.Dw.mult τ → (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inl (τ, m)) (-1))).ht z = -(O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inl (τ, m)) 1)).ht z := by sorry
