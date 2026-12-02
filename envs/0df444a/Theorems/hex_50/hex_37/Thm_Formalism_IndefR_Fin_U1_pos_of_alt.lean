-- Prove2me | Theorems.hex_50.hex_37.Thm_Formalism_IndefR_Fin_U1_pos_of_alt
-- name    : Formalism.IndefR.Fin.U1.pos_of_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:44.525991+00:00
-- url     : https://prove2.me/theorems/50376f98-4ac5-5aae-8ed5-f7b416ac20d8
-- title:
--   U1: pos of alt
-- statement:
--   The U1 construction uses the pos of alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L222-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L222-L264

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

theorem Formalism.IndefR.Fin.U1.pos_of_alt (lam : FirstPropositionFrame D →* Circle)
    (hrat : ∀ (x : FirstPropositionFrame D) (q : D.host.E), ((x : (AE D)ˣ) : AE D) = incA D q → lam x = 1)
    (hsplit : ∀ e, IsSplitIdem D e → ∀ x : FirstPropositionFrame D, SuppAtU D e (x : (AE D)ˣ) → lam x = 1)
    (W : Set (AF D.host.F × AF D.host.F))
    (hW : ∀ (a b : AF D.host.F) (h : a * a - DA Δ * (b * b) = 1), (a, b) ∈ W →
      0 < ((lam (mkU δ hδ Δ hΔ h) : Circle) : ℂ).re)
    (ε : InfinitePlace D.host.F → ℝ) (hε : ∀ w, 0 < ε w) (N1 N : ℕ) (hN : N ≠ 0)
    (hbasic : ∀ a b : AF D.host.F, (∀ w, ‖a.1 w - 1‖ < ε w ∧ ‖b.1 w‖ < ε w) →
      (∀ v, ‖a.2 v - 1‖ ≤ ‖(N1 : v.adicCompletion D.host.F)‖ ∧ ‖b.2 v‖ ≤ ‖(N1 : v.adicCompletion D.host.F)‖) →
        (a, b) ∈ W)
    (hNle : ∀ v : HeightOneSpectrum (𝓞 D.host.F),
      ‖(N : v.adicCompletion D.host.F)‖ ≤ ‖(N1 : v.adicCompletion D.host.F)‖)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS1 : ∀ v : HeightOneSpectrum (𝓞 D.host.F), v ∉ S → ‖(N1 : v.adicCompletion D.host.F)‖ = 1)
    (hSgood : ∀ v : HeightOneSpectrum (𝓞 D.host.F), v ∉ S → ‖(2 : v.adicCompletion D.host.F)‖ = 1 ∧
      ‖algebraMap D.host.F (v.adicCompletion D.host.F) Δ‖ = 1)
    (hΔ0 : Δ ≠ 0) (x : FirstPropositionFrame D) : 0 < ((lam x : Circle) : ℂ).re := by sorry
