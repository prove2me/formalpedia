-- Prove2me | Theorems.hex_6b.hex_2e.Thm_GlobalTheory_RealLift_SteepHarm_not_hw_of_uFree
-- name    : GlobalTheory.RealLift.SteepHarm.not_hw_of_uFree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:47:43.876962+00:00
-- url     : https://prove2.me/theorems/6b2ee1f3-dd73-5a5b-94e6-77137d05e74f
-- title:
--   Steep Harm: not hw of u Free
-- statement:
--   The Steep Harm construction uses the not hw of u Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L79-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L79-L114

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SteepHarm

theorem GlobalTheory.RealLift.SteepHarm.not_hw_of_uFree (P Q R S : ℕ) (μ : Ix R S → ℚ) (j : Fin S) (f : Pol P Q R S) (hj : Q ≤ (j : ℕ))
    (hμ : μ (.inr j) = 1 - cPair P Q)
    (hu : ∀ (i' : Fin P) (l : Fin S), pderiv ((.inl i', .inr l) : Ix P Q × Ix R S) f = 0)
    (hf : IsHW (fockAct2 P Q R S) μ f) : False := by sorry
