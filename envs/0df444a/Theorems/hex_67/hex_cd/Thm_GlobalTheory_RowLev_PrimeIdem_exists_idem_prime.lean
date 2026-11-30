-- Prove2me | Theorems.hex_67.hex_cd.Thm_GlobalTheory_RowLev_PrimeIdem_exists_idem_prime
-- name    : GlobalTheory.RowLev.PrimeIdem.exists_idem_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T19:32:52.473033+00:00
-- url     : https://prove2.me/theorems/67cd1ae7-6a38-4b5c-8707-09040b2dc66f
-- title:
--   Prime Idem: exists idem prime
-- statement:
--   The Prime Idem construction uses the exists idem prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimeIdempotentIntegralAdeles.lean#L48-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimeIdempotentIntegralAdeles.lean#L48-L119

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimeIdempotentIntegralAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev
open GlobalTheory.RowLev.PrimeIdem

theorem GlobalTheory.RowLev.PrimeIdem.exists_idem_prime {B R : Type} [CommRing B] [IsDedekindDomain B] [CommRing R] (ψ : B →+* R) (g : B)
    (hg : g ≠ 0) (e : R) (he : e * e = e)
    (hH : ∀ a : R, a * a - a ∈ Ideal.span {ψ g} → ∃ x, e * (a + ψ g * x) * (e * (a + ψ g * x)) = e * (a + ψ g * x))
    (hJ : ∀ r : R, ∃ s, e * (1 - ψ g * r) * s = e) (happ : ∀ z : R, ∃ b t, z = ψ b + ψ g * t)
    (w : HeightOneSpectrum B) (hgw : g ∈ w.asIdeal) (hew : 1 - e ∈ w.asIdeal.map ψ) :
    ∃ ε : R, ε * ε = ε ∧ e * ε = ε ∧ 1 - ε ∈ w.asIdeal.map ψ ∧
      (∀ u : HeightOneSpectrum B, u ≠ w → g ∈ u.asIdeal → ε ∈ u.asIdeal.map ψ) ∧
      (∀ z : R, z ∉ w.asIdeal.map ψ → ∃ t, z * t * ε = ε) ∧
      ∀ η ∈ w.asIdeal.map ψ, η * η = η → ε * η = 0 := by sorry
