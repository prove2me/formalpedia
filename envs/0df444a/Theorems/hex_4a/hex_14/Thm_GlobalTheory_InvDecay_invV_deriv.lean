-- Prove2me | Theorems.hex_4a.hex_14.Thm_GlobalTheory_InvDecay_invV_deriv
-- name    : GlobalTheory.InvDecay.invV_deriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:09:44.147892+00:00
-- url     : https://prove2.me/theorems/4a1420bc-2e3a-548b-8035-8683e6014baa
-- title:
--   Inv Decay: inv V deriv
-- statement:
--   The Inv Decay construction uses the inv V deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L155-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L155-L173

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvDecay.invV_deriv {N : ℕ} [Invertible (2 : AF F)] {ψ : AddChar (AF F) ℂ} {lam : InfinitePlace F → ℝ}
    {ν : Measure (AF F)} (hL : IsLam ψ lam) (hν : IsCov1 ν) {𝓓 : Set (Fin N → AF F)}
    (hD : IsAddFundamentalDomain (ratSub F N) 𝓓 (muV N ν)) {f f' : VA F N → ℂ} (hf : QuasiV ψ f)
    (l : Fin N) (w₀ : {w : InfinitePlace F // w.IsReal}) (z : Fin N → AF F)
    (hd : HasDerivAt (fun t : ℝ => invV ψ ν 𝓓 (heisV ψ (lineM l w₀ t) f) z) (invV ψ ν 𝓓 f' z) 0) :
    invV ψ ν 𝓓 f' z =
      (((2 * Real.pi * (lam w₀.1 * rc w₀ (fstA F (z l)))) : ℝ) * Complex.I) * invV ψ ν 𝓓 f z := by sorry
