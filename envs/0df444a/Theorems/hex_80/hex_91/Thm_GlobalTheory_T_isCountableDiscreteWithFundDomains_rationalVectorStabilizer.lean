-- Prove2me | Theorems.hex_80.hex_91.Thm_GlobalTheory_T_isCountableDiscreteWithFundDomains_rationalVectorStabilizer
-- name    : GlobalTheory.T.isCountableDiscreteWithFundDomains_rationalVectorStabilizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:01.742448+00:00
-- url     : https://prove2.me/theorems/8091a75d-bb15-5bb4-a9fb-9110c8d144be
-- title:
--   T: is Countable Discrete With Fund Domains rational Vector Stabilizer
-- statement:
--   The T construction uses the is Countable Discrete With Fund Domains rational Vector Stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsCountableDiscreteWithFundDomainsRationalVectorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsCountableDiscreteWithFundDomainsRationalVectorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCountableDiscreteWithFundDomainsRationalVector
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCountableDiscreteWithFundDomainsRationalVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCountableDiscreteWithFundDomains_rationalVectorStabilizer : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ x : Fin 1 → Fin M → E, hE σ J (x 0) (x 0) ≠ 0 → IsDiscreteWithDomains (HstabFin (AF F) σ J x) := by sorry
