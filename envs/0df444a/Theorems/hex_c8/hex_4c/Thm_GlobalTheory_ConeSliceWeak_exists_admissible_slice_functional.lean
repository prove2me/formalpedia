-- Prove2me | Theorems.hex_c8.hex_4c.Thm_GlobalTheory_ConeSliceWeak_exists_admissible_slice_functional
-- name    : GlobalTheory.ConeSliceWeak.exists_admissible_slice_functional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:57.74101+00:00
-- url     : https://prove2.me/theorems/c84cce12-1c6c-5a82-a581-40302cb06580
-- title:
--   Cone Slice Weak: exists admissible slice functional
-- statement:
--   The Cone Slice Weak construction uses the exists admissible slice functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLevelMeasure.lean#L180-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLevelMeasure.lean#L180-L199

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_33.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLevelMeasure
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSliceWeak
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ConeSliceWeak.exists_admissible_slice_functional (c : κ → FiniteAdeleRing (𝓞 F) F) (T : SInf F κ →L[ℂ] ℂ) :
    ∃ l ∈ (adeleClass F).adm κ, ∀ (Ψ : (κ → AF F) → ℂ) (f : SInf F κ), (∀ s, f s = Ψ (pt c s)) → l Ψ = T f := by sorry
