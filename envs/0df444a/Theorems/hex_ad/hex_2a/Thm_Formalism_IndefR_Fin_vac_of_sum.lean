-- Prove2me | Theorems.hex_ad.hex_2a.Thm_Formalism_IndefR_Fin_vac_of_sum
-- name    : Formalism.IndefR.Fin.vac_of_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:00:50.234541+00:00
-- url     : https://prove2.me/theorems/ad2ac09e-3bed-5c0c-952a-d242efa541d6
-- title:
--   Fin: vac of sum
-- statement:
--   The Fin construction uses the vac of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceSum.lean#L46-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceSum.lean#L46-L82

import Definitions.hex_76.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceInst
import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)

theorem Formalism.IndefR.Fin.vac_of_sum (Λ : AddSubgroup (WO S T)) (f₀ : WO S T → ℂ) {ι : Type*} (P : Finset ι) (es : ι → AE D)
    (hes : ∀ i ∈ P, es i * es i = es i)
    (horth : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → es i * cA D (es j) = 0)
    (hΛ : ∀ i ∈ P, ∀ u ∈ Λ, u.map (fun a => es i * a) ∈ Λ)
    (hvac : ∀ i ∈ P, ∀ u ∈ Λ, IsHalf (es i) u → heisO ψ S T u f₀ = f₀) :
    ∀ u ∈ Λ, IsHalf (∑ i ∈ P, es i) u → heisO ψ S T u f₀ = f₀ := by sorry
