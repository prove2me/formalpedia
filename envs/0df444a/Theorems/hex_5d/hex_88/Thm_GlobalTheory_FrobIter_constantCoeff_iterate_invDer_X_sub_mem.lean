-- Prove2me | Theorems.hex_5d.hex_88.Thm_GlobalTheory_FrobIter_constantCoeff_iterate_invDer_X_sub_mem
-- name    : GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:43:29.338722+00:00
-- url     : https://prove2.me/theorems/5d88fbce-cf3e-5889-811a-61c115a01f4f
-- title:
--   Frob Iter: constant Coeff iterate inv Der X sub mem
-- statement:
--   The Frob Iter construction uses the constant Coeff iterate inv Der X sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffPIterateInvariantDerivationCoord.lean#L39-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffPIterateInvariantDerivationCoord.lean#L39-L135

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomialStatement
import Definitions.hex_94.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationLinearStatement
import Definitions.hex_f3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapInvariantDerivationFormalGroupLawIterateStatement
import Definitions.hex_b7.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMemStatement
import Definitions.hex_8c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationCongrStatement
import Definitions.hex_c9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffQuasiLogarithmIntegralLowDegreeStatement
import Definitions.hex_22.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffPIterateInvariantDerivationCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open GlobalTheory GlobalTheory.FrobIter

theorem GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (l : MvPowerSeries (Fin d) Q) (j : Fin d), QL μ ⊤ l → In (RingHom.ker θ) (cob1 (up Q μ) l) → lin l = Pi.single j 1 → ∀ c : Fin d → B, (∀ i, algebraMap B Q (c i) = (p : Q) * coeff (Finsupp.single i p) l) → ∀ u : Fin d → B, constantCoeff ((invDer μ u)^[p] (X j)) - ∑ i, c i * u i ^ p ∈ RingHom.ker θ ⊔ Ideal.span {(p : B)} := by sorry
