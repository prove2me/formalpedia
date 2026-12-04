-- Prove2me | Theorems.hex_b8.hex_90.Thm_GlobalTheory_T_hyperbolicCoordinates_integral_sigma_sq_fixed
-- name    : GlobalTheory.T.hyperbolicCoordinates_integral_sigma_sq_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:24:17.141755+00:00
-- url     : https://prove2.me/theorems/b8901419-c91e-5db8-823e-c451f0904b8d
-- title:
--   T: hyperbolic Coordinates integral sigma sq fixed
-- statement:
--   The T construction uses the hyperbolic Coordinates integral sigma sq fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesIntegralSigmaSqFixedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesIntegralSigmaSqFixedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c3.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIntegralSigmaSqFixed
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_5a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIntegralSigmaSqFixedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hyperbolicCoordinates_integral_sigma_sq_fixed : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p) (om oms : Fin (nP D p / 2) → MaximalUnramifiedExtension p) (R : Finset (OrbitPlaces.Pl D)) (N N' r : ℕ) (g : OrbitPlaces.Pl D → Fin N → Fin N' → Fin r → MaximalUnramifiedExtension p), OrbitPlaces.OrbOK D p → (∀ x : MaximalUnramifiedExtension p, ‖x‖ ≤ 1 → ‖σ x‖ ≤ 1) → OwOK (nP D p) σ om oms → (∀ z a b i, ‖g z a b i‖ ≤ 1) → (∀ z a b i, σ (σ (g z a b i)) = g (posPl D p z 2) a b i) → (∀ e i, ‖fOf D p σ om R g e i‖ ≤ 1 ∧ σ (σ (fOf D p σ om R g e i)) = fOf D p σ om R g e i) ∧ (∀ e i, ‖fOf' D p σ oms R g e i‖ ≤ 1 ∧ σ (σ (fOf' D p σ oms R g e i)) = fOf' D p σ oms R g e i) := by sorry
