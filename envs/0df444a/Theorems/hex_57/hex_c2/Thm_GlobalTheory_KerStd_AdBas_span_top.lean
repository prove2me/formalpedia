-- Prove2me | Theorems.hex_57.hex_c2.Thm_GlobalTheory_KerStd_AdBas_span_top
-- name    : GlobalTheory.KerStd.AdBas.span_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:44.830764+00:00
-- url     : https://prove2.me/theorems/57c2220c-468a-5472-b3f8-d98a8794d60e
-- title:
--   Ad Bas: span top
-- statement:
--   The Ad Bas construction uses the span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L99-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L99-L133

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.AdBas
open GlobalTheory.JetTieCompare
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.KerStd.AdBas.span_top (D : D7) (ρ : D.host.E →+* ℂ_[p]) {N : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (P : Matrix (Fin N) (Fin N) D.host.E) (h1 : (P.map ρ).det ≠ 0)
    (h3 : ∀ a, ∃ (n : ℕ) (r : Fin n → ℂ_[p]) (x : Fin n → Fin N → D.host.E), (∀ k, ‖r k‖ ≤ 1) ∧ (∀ k, x k ∈ L) ∧
      ∀ i, (P.map ρ) i a = ∑ k, r k * ρ (x k i)) :
    Submodule.span D.host.E (L : Set (Fin N → D.host.E)) = ⊤ := by sorry
