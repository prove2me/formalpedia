-- Prove2me | Theorems.hex_a4.hex_a0.Thm_GlobalTheory_Glob_IntegralWittCoefficients_genusOne_datum_inhabited
-- name    : GlobalTheory.Glob.IntegralWittCoefficients.genusOne_datum_inhabited
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:26.735134+00:00
-- url     : https://prove2.me/theorems/a4a0ff61-298a-5167-9f80-974031b40a63
-- title:
--   Integral Witt Coefficients: genus One datum inhabited
-- statement:
--   The Integral Witt Coefficients construction uses the genus One datum inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDiscriminantTwelfthRootOfIdeal.lean#L69-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDiscriminantTwelfthRootOfIdeal.lean#L69-L84

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients

theorem GlobalTheory.Glob.IntegralWittCoefficients.genusOne_datum_inhabited (p : ℕ) [Fact p.Prime] :
    (∀ (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ) (C : WeierstrassCurve.VariableChange ℂ_[p]),
      IsModelU lam Λ C → ∃ wq ex : PowerSeries ℂ_[p], (⟨lam, Λ, C, wq, ex⟩ : G1 p).Ok) ∧
    Nonempty (Qbar →+* ℂ_[p]) ∧
    ∀ D : D7,
      (∀ (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), IsCurveIdeal D cc →
        Nat.Coprime (Ideal.absNorm cc) p → IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
        ∃ g : G1 p, g.lam = lam ∧ At D cc δ g) ∧
      (IsCurveIdeal D ⊤ ∧ Nat.Coprime (Ideal.absNorm (⊤ : Ideal (𝓞 D.host.K))) p) ∧
      (∀ cc : Ideal (𝓞 D.host.K), ∃ δ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ) ∧
      (∃ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : G1 p), At D cc δ g) ∧
      ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : G1 p),
        At D cc δ g ↔ GL3Theta.At D cc δ ⟨g.lam, g.abelian₂, g.C, g.wq, g.ex⟩ := by sorry
