-- Prove2me | Theorems.hex_71.hex_42.Thm_GlobalTheory_LowIrr_stable_of_rowOp
-- name    : GlobalTheory.LowIrr.stable_of_rowOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:47:31.819099+00:00
-- url     : https://prove2.me/theorems/7142d5c4-ac2c-5b15-bf8e-0bcc565835dd
-- title:
--   Low Irr: stable of row Op
-- statement:
--   The Low Irr construction uses the stable of row Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentIrreducible.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentIrreducible.lean#L18-L35

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_22.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableDisjoint
import Definitions.hex_30.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JointHighestWeightHarmonicMultiplicityOneCoverin
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Definitions.hex_8e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormulaStatement
import Definitions.hex_ab.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishingStatement
import Definitions.hex_35.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighestStatement
import Definitions.hex_04.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStableStatement
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentIrreducible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowIrr
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.LowIrr.stable_of_rowOp {P Q R S : ℕ} (x : ℚ) (k k' : ℕ) (h1 : x - cPair R S = k) (h2 : x + cPair R S = k')
    (N : Submodule ℂ (Pol P Q R S)) (hNV : N ≤ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k'))
    (hN : ∀ Z : Mat R S, IsKC Z → ∀ f ∈ N, fockAct2 P Q R S Z f ∈ N) :
    (∀ (c d : Fin R), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (zR P Q R S) c d w ∈ N) ∧
      ∀ (c d : Fin S), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (yS P Q R S) c d w ∈ N := by sorry
