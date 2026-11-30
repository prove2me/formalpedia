-- Prove2me | Theorems.hex_d1.hex_e6.Thm_GlobalTheory_HalfIdem_exists_half_abstract
-- name    : GlobalTheory.HalfIdem.exists_half_abstract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:56:43.535367+00:00
-- url     : https://prove2.me/theorems/d1e65039-dddf-5771-888c-23a7ac75dfca
-- title:
--   Half Idem: exists half abstract
-- statement:
--   The Half Idem construction uses the exists half abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L124-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L124-L248

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_5e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfIdem
open GlobalTheory.SplitIdem

theorem GlobalTheory.HalfIdem.exists_half_abstract {F T T' : Type} [Field F] [NumberField F] [CommRing T] [CommRing T']
    (j : AF F →+* T) (c : T →+* T) (p : T →+* T') (δ : T) (n : ℕ) (hn0 : n ≠ 0) (hinj : Function.Injective j)
    (hcj : ∀ a, c (j a) = j a) (hcδ : c δ = -δ) (hδ2 : δ * δ = -(n : T))
    (hdec : ∀ z, ∃ a b, z = j a + j b * δ) (hinf : ∀ α, p (j (pairA F 0 α)) = 0) :
    ∃ ε : T, ε * ε = ε ∧ ε * c ε = 0 ∧ p ε = 0 ∧
      (∀ e, (e * e = e ∧ e * c e = 0 ∧ ∃ v η, (∃ α : Af F, η = pairA F 0 α ∧ evalV F v α = 1 ∧
          ∀ v', v' ≠ v → evalV F v' α = 0) ∧ e + c e = j η) →
        (ε * e = e ∧ ε * c e = 0) ∨ (ε * e = 0 ∧ ε * c e = c e)) ∧
      ∀ v η, ((∃ α : Af F, η = pairA F 0 α ∧ evalV F v α = 1 ∧ ∀ v', v' ≠ v → evalV F v' α = 0) ∧
        ¬ ∃ e : T, (e * e = e ∧ e * c e = 0 ∧ ∃ v η, (∃ α : Af F, η = pairA F 0 α ∧ evalV F v α = 1 ∧
          ∀ v', v' ≠ v → evalV F v' α = 0) ∧ e + c e = j η) ∧ e + c e = j η) → j η * ε = 0 := by sorry
