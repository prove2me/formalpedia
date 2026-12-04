-- Prove2me | Theorems.hex_af.hex_6b.Thm_GlobalTheory_RealLift_SteepHarm_eq_zero_of_euler_of_raise
-- name    : GlobalTheory.RealLift.SteepHarm.eq_zero_of_euler_of_raise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:38:14.593057+00:00
-- url     : https://prove2.me/theorems/af6bb196-c676-5329-8549-2780485c28de
-- title:
--   Steep Harm: eq zero of euler of raise
-- statement:
--   The Steep Harm construction uses the eq zero of euler of raise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L13-L32

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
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

theorem GlobalTheory.RealLift.SteepHarm.eq_zero_of_euler_of_raise {σ : Type} [DecidableEq σ] (n : ℕ) (x : Fin n × Fin n → σ) (y : Fin n → σ) (hx : Function.Injective x)
    (f : MvPolynomial σ ℂ) (hE : ∑ i, X (y i) * pderiv (y i) f = f)
    (hK : ∀ k : Fin n, ∑ i, X (x (i, k)) * pderiv (y i) f = 0) : f = 0 := by sorry
