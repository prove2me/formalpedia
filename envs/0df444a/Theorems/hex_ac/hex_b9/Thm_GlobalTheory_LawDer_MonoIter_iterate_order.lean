-- Prove2me | Theorems.hex_ac.hex_b9.Thm_GlobalTheory_LawDer_MonoIter_iterate_order
-- name    : GlobalTheory.LawDer.MonoIter.iterate_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:15.203399+00:00
-- url     : https://prove2.me/theorems/acb9dd88-8d81-583f-ae88-55b73a60b290
-- title:
--   Mono Iter: iterate order
-- statement:
--   The Mono Iter construction uses the iterate order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIterateInvariantDerivationMonomial.lean#L247-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIterateInvariantDerivationMonomial.lean#L247-L259

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawLeibnizStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LawDer GlobalTheory.LawDer.MonoIter
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.LawDer.MonoIter.iterate_order (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hc : ∀ i, constantCoeff (μ i) = 0) (u : Fin d → R) :
    ∀ (k m : ℕ) (F : MvPowerSeries (Fin d) R), (∀ β : Fin d →₀ ℕ, β.degree < m + k → coeff β F = 0) →
      ∀ β : Fin d →₀ ℕ, β.degree < m → coeff β ((invDer μ u)^[k] F) = 0 := by sorry
