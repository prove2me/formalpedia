-- Prove2me | Theorems.hex_74.hex_45.Thm_PositivityTheory_SiegelWeilFormula_Aeis_eis_half_plane_w
-- name    : PositivityTheory.SiegelWeilFormula.Aeis.eis_half_plane_w
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:55.739569+00:00
-- url     : https://prove2.me/theorems/7445611e-b068-58c1-882a-af2710d0627c
-- title:
--   Aeis: eis half plane w
-- statement:
--   The Aeis construction uses the eis half plane w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicEisensteinSeries/EisHalfPlaneW.lean#L20-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicEisensteinSeries/EisHalfPlaneW.lean#L20-L71

import Definitions.hex_b3.hex_12.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_GodementSumW
import Definitions.hex_a5.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBound
import Definitions.hex_71.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesContinuation
import Definitions.hex_e2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVerticalBound
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Definitions.hex_01.hex_4d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_GrowForms
import Definitions.hex_a1.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_EisHalfPlaneW
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.SiegelEis GlobalTheory.CompanionTheory.EisHalf
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Aeis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.Aeis.eis_half_plane_w {B : Base F E} (hB : B.IsGood σ) {b : GL (Fin n ⊕ Fin n) E} {K : Subgroup (G2 σ Y)}
    {a : G2 σ Y → ℝ} (hb : IsFrame2 σ Y b) (hK : IsStdK (σ := σ) (Y := Y) B b K) (hH : IsHgt K a) (χ : Chr F E) (s₁ : ℂ)
    (f : G2 σ Y → ℂ) (hf : IsSec K χ s₁ f) :
    ∃ Ê : ℂ → G2 σ Y → ℂ, ∃ t : ℝ, (∀ s : ℂ, t < s.re → ∀ x, HasSum (eisTerm (flat a f s₁ s) x) (Ê s x)) ∧
      ∀ x, DifferentiableOn ℂ (Ê · x) {s | t < s.re} := by sorry
