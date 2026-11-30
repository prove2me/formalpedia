-- Prove2me | Theorems.hex_89.hex_42.Thm_GlobalTheory_WeilM_thetaSum_summable_linear
-- name    : GlobalTheory.WeilM.thetaSum_summable_linear
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:38.661638+00:00
-- url     : https://prove2.me/theorems/89422a53-0006-506d-92e0-18ace238ef89
-- title:
--   Weil M: theta Sum summable linear
-- statement:
--   The Weil M construction uses the theta Sum summable linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L246-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L246-L259

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open GlobalTheory GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F]
open NumberField IsDedekindDomain
open scoped Classical
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.WeilM.thetaSum_summable_linear (κ : Type) [Fintype κ] :
    (∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      Summable fun ξ : κ → F => Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i))) ∧
    (∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      Summable fun ξ : κ → F => ‖Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i))‖) ∧
    (∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ, ∀ Ψ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      _root_.GlobalTheory.WeilM.thetaSum F (Φ + Ψ) =
        _root_.GlobalTheory.WeilM.thetaSum F Φ + _root_.GlobalTheory.WeilM.thetaSum F Ψ) ∧
    (∀ (c : ℂ), ∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      _root_.GlobalTheory.WeilM.thetaSum F (c • Φ) = c * _root_.GlobalTheory.WeilM.thetaSum F Φ) := by sorry
