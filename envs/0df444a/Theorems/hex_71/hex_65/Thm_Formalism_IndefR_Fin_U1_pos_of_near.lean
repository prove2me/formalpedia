-- Prove2me | Theorems.hex_71.hex_65.Thm_Formalism_IndefR_Fin_U1_pos_of_near
-- name    : Formalism.IndefR.Fin.U1.pos_of_near
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:43.665522+00:00
-- url     : https://prove2.me/theorems/7165b3d2-ee54-539a-b785-a52c635fd795
-- title:
--   U1: pos of near
-- statement:
--   The U1 construction uses the pos of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L172-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L172-L218

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7} (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
include hδ0

theorem Formalism.IndefR.Fin.U1.pos_of_near (lam : FirstPropositionFrame D →* Circle)
    (hsplit : ∀ e, IsSplitIdem D e → ∀ x : FirstPropositionFrame D, SuppAtU D e (x : (AE D)ˣ) → lam x = 1)
    (W : Set (AF D.host.F × AF D.host.F))
    (hW : ∀ (a b : AF D.host.F) (h : a * a - DA Δ * (b * b) = 1), (a, b) ∈ W →
      0 < ((lam (mkU δ hδ Δ hΔ h) : Circle) : ℂ).re)
    (ε : InfinitePlace D.host.F → ℝ) (N1 N : ℕ)
    (hbasic : ∀ a b : AF D.host.F, (∀ w, ‖a.1 w - 1‖ < ε w ∧ ‖b.1 w‖ < ε w) →
      (∀ v, ‖a.2 v - 1‖ ≤ ‖(N1 : v.adicCompletion D.host.F)‖ ∧ ‖b.2 v‖ ≤ ‖(N1 : v.adicCompletion D.host.F)‖) →
        (a, b) ∈ W)
    (hNle : ∀ v : HeightOneSpectrum (𝓞 D.host.F),
      ‖(N : v.adicCompletion D.host.F)‖ ≤ ‖(N1 : v.adicCompletion D.host.F)‖)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS1 : ∀ v : HeightOneSpectrum (𝓞 D.host.F), v ∉ S → ‖(N1 : v.adicCompletion D.host.F)‖ = 1)
    (hSgood : ∀ v : HeightOneSpectrum (𝓞 D.host.F), v ∉ S → ‖(2 : v.adicCompletion D.host.F)‖ = 1 ∧
      ‖algebraMap D.host.F (v.adicCompletion D.host.F) Δ‖ = 1)
    (A B : AF D.host.F) (hAB : A * A - DA Δ * (B * B) = 1)
    (hinf : ∀ w, ‖A.1 w - 1‖ < ε w ∧ ‖B.1 w‖ < ε w)
    (hfin : ∀ v ∈ S, ‖A.2 v - 1‖ < ‖(N : v.adicCompletion D.host.F)‖ ∧
      ‖B.2 v‖ < ‖(N : v.adicCompletion D.host.F)‖) :
    0 < ((lam (mkU δ hδ Δ hΔ hAB) : Circle) : ℂ).re := by sorry
