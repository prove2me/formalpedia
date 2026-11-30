-- Prove2me | Theorems.hex_ba.hex_a4.Thm_GlobalTheory_RationalStabiliserDomains_isDiscreteWithDomains_HstabFin
-- name    : GlobalTheory.RationalStabiliserDomains.isDiscreteWithDomains_HstabFin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:47.91634+00:00
-- url     : https://prove2.me/theorems/baa488e1-1ec0-53e6-a8b4-8892df4beab0
-- title:
--   Rational Stabiliser Domains: is Discrete With Domains Hstab Fin
-- statement:
--   The Rational Stabiliser Domains construction uses the is Discrete With Domains Hstab Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsCountableDiscreteWithFundDomainsRationalVector.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsCountableDiscreteWithFundDomainsRationalVector.lean#L23-L31

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_0d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCountableDiscreteWithFundDomainsRationalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure MeasureTheory
open GlobalTheory GlobalTheory.RationalStabiliserDomains

theorem GlobalTheory.RationalStabiliserDomains.isDiscreteWithDomains_HstabFin : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ x : Fin 1 → Fin M → E, hE σ J (x 0) (x 0) ≠ 0 → IsDiscreteWithDomains (HstabFin (AF F) σ J x) := by sorry
