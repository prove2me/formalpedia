-- Prove2me | Theorems.hex_a9.hex_f4.Thm_GlobalTheory_HolDict_Uniq_local_zero
-- name    : GlobalTheory.HolDict.Uniq.local_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:02.008974+00:00
-- url     : https://prove2.me/theorems/a9f40d65-30cb-56e0-9e6d-5739a31a1124
-- title:
--   Uniq: local zero
-- statement:
--   The Uniq construction uses the local zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTypeEqZeroOfTorusLawAtOne.lean#L133-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTypeEqZeroOfTorusLawAtOne.lean#L133-L226

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Uniq
open Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.HolDict.Uniq.local_zero {Q : (ι → Fin n → Fin n → ℂ) → ℂ} {Ω : Set (ι → Fin n → Fin n → ℂ)} (hΩ : Ω ∈ 𝓝 (oneE ι n))
    (hQ : DifferentiableOn ℂ Q Ω)
    (hb : ∀ y ∈ Ω, ∀ b : ι → Mt n, (∀ τ, UpT (b τ)) → Q y = 0 → Q (fun τ => (Matrix.of (y τ) * b τ : Mt n)) = 0)
    (hd : ∀ y ∈ Ω, ∀ y' ∈ Ω, ∀ s : ι → Fin n → ℝ,
      (∀ τ, Matrix.of (y' τ) * diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) =
        diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) * Matrix.of (y τ)) → Q y' = Q y)
    (h1 : Q (oneE ι n) = 0) : Q =ᶠ[𝓝 (oneE ι n)] 0 := by sorry
