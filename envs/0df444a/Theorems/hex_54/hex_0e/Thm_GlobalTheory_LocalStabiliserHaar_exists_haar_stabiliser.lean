-- Prove2me | Theorems.hex_54.hex_0e.Thm_GlobalTheory_LocalStabiliserHaar_exists_haar_stabiliser
-- name    : GlobalTheory.LocalStabiliserHaar.exists_haar_stabiliser
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:33:52.474447+00:00
-- url     : https://prove2.me/theorems/540ee3da-e49a-592b-8b17-694bc630ef20
-- title:
--   Local Stabiliser Haar: exists haar stabiliser
-- statement:
--   The Local Stabiliser Haar construction uses the exists haar stabiliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHaarFrameStabiliserCompatibleFibre.lean#L31-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHaarFrameStabiliserCompatibleFibre.lean#L31-L73

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_d0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFactsStatement
import Definitions.hex_00.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbitStatement
import Definitions.hex_92.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureLocalUnitaryInvariantStatement
import Definitions.hex_9b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramFibreMeasureFreeTupleNeZeroFiniteStatement
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZeroStatement
import Definitions.hex_fb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulLocalWittFreeTupleGramStatement
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.LocalStabiliserHaar

theorem GlobalTheory.LocalStabiliserHaar.exists_haar_stabiliser : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∀ (hT : ∀ i j, σ (gramE σ J (F0 P) j i) = gramE σ J (F0 P) i j), ∀ (μ : Measure (Fin (r + 1) → Fin n → Fv F v ⊗[F] E)) (ν : Measure (HermR (Fv F v) σ (r + 1))), μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → ∀ fib : HermR (Fv F v) σ (r + 1) → Measure (Fin (r + 1) → Fin n → Fv F v ⊗[F] E), IsFibreFamily μ (gramR (Fv F v) σ J) Subtype.val {X | LinearIndependent (Fv F v ⊗[F] E) X} ν Set.univ fib → ∀ μG : Measure (HA (Fv F v) σ J), μG.IsHaarMeasure → ∃ μ0 : Measure (S0 (Fv F v) σ J P), μ0.IsHaarMeasure ∧ ((fib (hermOf (Fv F v) σ (gramE σ J (F0 P)) hT)) {y | ¬ ∃ g : HA (Fv F v) σ J, g • ratTup (Fv F v) (F0 P) = y} = 0 ∧ ∀ f : HA (Fv F v) σ J → ℝ≥0∞, Measurable f → ∀ s : (Fin (r + 1) → Fin n → Fv F v ⊗[F] E) → HA (Fv F v) σ J, (∀ y, (∃ g : HA (Fv F v) σ J, g • ratTup (Fv F v) (F0 P) = y) → s y • ratTup (Fv F v) (F0 P) = y) → ∫⁻ g, f g ∂μG = ∫⁻ y, ∫⁻ h', f (s y * (h' : HA (Fv F v) σ J)) ∂μ0 ∂(fib (hermOf (Fv F v) σ (gramE σ J (F0 P)) hT))) := by sorry
