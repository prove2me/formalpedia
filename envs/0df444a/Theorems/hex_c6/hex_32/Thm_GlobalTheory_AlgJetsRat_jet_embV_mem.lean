-- Prove2me | Theorems.hex_c6.hex_32.Thm_GlobalTheory_AlgJetsRat_jet_embV_mem
-- name    : GlobalTheory.AlgJetsRat.jet_embV_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:48.695377+00:00
-- url     : https://prove2.me/theorems/c632e6e8-29b1-517f-af7c-f46bc444a549
-- title:
--   Alg Jets Rat: jet emb V mem
-- statement:
--   The Alg Jets Rat construction uses the jet emb V mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicJetsOfAlgebraicTaylor.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicJetsOfAlgebraicTaylor.lean#L13-L21

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransport
import Definitions.hex_48.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicJetsOfAlgebraicTaylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.AlgJetsRat
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.AlgJetsRat.jet_embV_mem (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (F : VC D N N' → ℂ) (hF : ContDiff ℂ ⊤ F)
    (hT : ∀ α, taylor D F α ∈ Qbar) {m : ℕ} (A : Fin m → Matrix (Fin N') (Fin N) D.host.E) :
    iteratedFDeriv ℂ m F 0 (fun j => embV D (tor0 D cc δ) (A j)) ∈ Qbar := by sorry
