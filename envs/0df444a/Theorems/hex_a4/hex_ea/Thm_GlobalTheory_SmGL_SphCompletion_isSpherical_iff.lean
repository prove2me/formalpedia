-- Prove2me | Theorems.hex_a4.hex_ea.Thm_GlobalTheory_SmGL_SphCompletion_isSpherical_iff
-- name    : GlobalTheory.SmGL.SphCompletion.isSpherical_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:18:23.60205+00:00
-- url     : https://prove2.me/theorems/a4ea8d4a-4120-49cb-bc94-61d6ffb7b3f1
-- title:
--   Sph Completion: is Spherical iff
-- statement:
--   The Sph Completion construction uses the is Spherical iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFixedIff.lean#L184-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFixedIff.lean#L184-L215

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaHalfMulUnrTorus
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Theorems.hex_03.hex_35.Thm_GlobalTheory_LGrp_isSpherical_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel MeasureTheory NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.SphCompletion
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
open ValuativeRel MeasureTheory NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.SmGL.SphCompletion.isSpherical_iff : ∀ (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (α : Fin n → ℂˣ)
    (φ : GL (Fin n) (v.adicCompletion F) → ℂ),
    letI := _root_.GlobalTheory.LocalData.complRel v; haveI := _root_.GlobalTheory.LocalData.isLocalField v;
    (_root_.Formalism.UG.IsSpherical F v (fun i => (α i : ℂ)) φ ↔
      ∃ f ∈ _root_.GlobalTheory.PRep.fixed
          (_root_.GlobalTheory.SmGL.prinSeries fun i => _root_.GlobalTheory.SmGL.unrChar (v.adicCompletion F) (α i))
          (_root_.GlobalTheory.SplitWeil.KO (v.adicCompletion F) (Fin n)), f.1.1 = φ) := by sorry
