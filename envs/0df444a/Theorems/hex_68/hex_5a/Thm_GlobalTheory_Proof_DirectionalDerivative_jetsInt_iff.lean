-- Prove2me | Theorems.hex_68.hex_5a.Thm_GlobalTheory_Proof_DirectionalDerivative_jetsInt_iff
-- name    : GlobalTheory.Proof.DirectionalDerivative.jetsInt_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:59:17.279044+00:00
-- url     : https://prove2.me/theorems/685a31f7-6209-44ee-a519-10e2b8130942
-- title:
--   Directional Derivative: jets Int iff
-- statement:
--   The Directional Derivative construction uses the jets Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L136-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L136-L147

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
variable (Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E))

theorem GlobalTheory.Proof.DirectionalDerivative.jetsInt_iff (G : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    JetsInt D lam Y G ↔ ∀ l : List (Matrix (Fin N') (Fin N) D.host.E), (∀ y ∈ l, y ∈ Y) →
      ‖constantCoeff (derList D lam l G)‖ ≤ 1 := by sorry
