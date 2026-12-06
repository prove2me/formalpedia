-- Prove2me | Theorems.hex_80.hex_d1.Thm_GlobalTheory_CompanionTheory_AnalyticBound_exists_coords
-- name    : GlobalTheory.CompanionTheory.AnalyticBound.exists_coords
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T23:30:29.917456+00:00
-- url     : https://prove2.me/theorems/80d172f2-6afc-5d4c-9108-a105b5253854
-- title:
--   Analytic Bound: exists coords
-- statement:
--   The Analytic Bound construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiePowerL2FactorialBound.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiePowerL2FactorialBound.lean#L60-L67

import Mathlib
import Definitions.hex_1b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewAdjointCasimirSpectralStatement
import Definitions.hex_13.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointL2Statement
import Definitions.hex_5f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenterStatement
import Definitions.hex_e3.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesLieActionStatement
import Definitions.hex_df.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimStableSubspaceStatement
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_7f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiePowerL2FactorialBound
import Theorems.hex_50.hex_f6.Thm_Formalism_DivisionValues_StepBAux_exists_coords
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnalyticBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.AnalyticBound.exists_coords {W Y : Submodule ℂ (Sm E a)} (hYW : Y ≤ W) {m : ℕ} (b : Module.Basis (Fin m) ℂ Y)
    {T' : Module.End ℂ W} {T : Module.End ℂ (Sm E a)} (hI : Restricts W T' T) (hT : ∀ u ∈ Y, T u ∈ Y) :
    ∃ d : Fin m → Fin m → ℂ, ∀ e, T' ⟨(b e).1, hYW (b e).2⟩ = ∑ f, d e f • (⟨(b f).1, hYW (b f).2⟩ : W) := by sorry
