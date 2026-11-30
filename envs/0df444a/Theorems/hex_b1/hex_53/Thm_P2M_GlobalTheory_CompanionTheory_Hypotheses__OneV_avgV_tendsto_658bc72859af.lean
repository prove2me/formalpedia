-- Prove2me | Theorems.hex_b1.hex_53.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_avgV_tendsto_658bc72859af
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_avgV_tendsto_658bc72859af
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:46:28.838026+00:00
-- url     : https://prove2.me/theorems/b15341d4-03ca-52d7-9a03-7bab724937d7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V avg V tendsto 658bc72859af: P2 M Global Theory Companion Theory Hypotheses  One V avg V tendsto 658bc72859af
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V avg V tendsto 658bc72859af construction uses the P2 M Global Theory Companion Theory Hypotheses  One V avg V tendsto 658bc72859af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FibreMassEq.lean#L100-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FibreMassEq.lean#L100-L189

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_48.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContinuousHermScal
import Definitions.hex_1a.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarMeasureNonunitsNull
import Definitions.hex_ce.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsFibreFamilyLength
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory.CompanionTheory.Hypotheses₂.OneV.AvgV

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_avgV_tendsto_658bc72859af : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 2 < M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (lv : Measure (Fv F v)), GlobalTheory.CompanionTheory.SW.IsStdV v lv → ∀ mv : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E), GlobalTheory.CompanionTheory.SW.IsGramFib (Fv F v) σ J 1 (GlobalTheory.CompanionTheory.SW.coordW (Fv F v) b lv 1 M) (GlobalTheory.CompanionTheory.SW.coordHerm (Fv F v) σ b lv 1) mv → ∀ c : Fv F v, c ≠ 0 → ∀ A : Set (Fin 1 → Fin M → Fv F v ⊗[F] E), IsCompact A → IsOpen A → ∀ U : ℕ → Set (Fv F v), (∀ k, IsCompact (U k) ∧ IsOpen (U k) ∧ (0 : Fv F v) ∈ U k) → Filter.Tendsto U Filter.atTop (nhds (0 : Fv F v)).smallSets → (∀ k, MeasurableSet (A ∩ {X | c - qR (Fv F v) σ J (X 0) ∈ U k}) ∧ GlobalTheory.CompanionTheory.SW.coordW (Fv F v) b lv 1 M (A ∩ {X | c - qR (Fv F v) σ J (X 0) ∈ U k}) ≠ ⊤) ∧ Filter.Tendsto (fun k => (GlobalTheory.CompanionTheory.SW.coordW (Fv F v) b lv 1 M (A ∩ {X | c - qR (Fv F v) σ J (X 0) ∈ U k})).toReal / (lv (U k)).toReal) Filter.atTop (nhds (mv (GlobalTheory.CompanionTheory.SW.hermScal (Fv F v) σ c) A).toReal) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«avgV_tendsto» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_avgV_tendsto_658bc72859af
