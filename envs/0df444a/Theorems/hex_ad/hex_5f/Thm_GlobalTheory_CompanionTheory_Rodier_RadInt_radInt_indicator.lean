-- Prove2me | Theorems.hex_ad.hex_5f.Thm_GlobalTheory_CompanionTheory_Rodier_RadInt_radInt_indicator
-- name    : GlobalTheory.CompanionTheory.Rodier.RadInt.radInt_indicator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:08.42838+00:00
-- url     : https://prove2.me/theorems/ad5fc5b6-1df5-5162-938d-7e4561bea403
-- title:
--   Rad Int: rad Int indicator
-- statement:
--   The Rad Int construction uses the rad Int indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellJacquetIntegralVolume.lean#L208-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellJacquetIntegralVolume.lean#L208-L242

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_1b.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormal
import Definitions.hex_17.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosed
import Definitions.hex_6f.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinear
import Definitions.hex_c2.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentConjugationMeasureInvariant
import Definitions.hex_03.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellFunctionCompactSupportUnipotentStatement
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_79.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupOfFinset
import Definitions.hex_53.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetIntegralVolume
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.RadInt
open MeasureTheory
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {h N : ℕ} {d : Fin h → ℕ} {hd : ∑ a, d a = N}
variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Levi k fun a => Fin (d a)) W}
variable [MeasurableSpace (unipU k d hd)] [BorelSpace (unipU k d hd)]

theorem GlobalTheory.CompanionTheory.Rodier.RadInt.radInt_indicator {ψ : AddChar k Circle} (hψ : Continuous ψ) (hρ : IsSmooth ρ) (μ : Measure (unipU k d hd))
    [μ.IsHaarMeasure] (L₀ : Subgroup (GL (Fin N) k)) (hLU : L₀ ≤ unipU k d hd) (hLc : IsCompact (L₀ : Set (GL (Fin N) k)))
    (hLo : ∃ O : Set (GL (Fin N) k), IsOpen O ∧ O ∩ (unipU k d hd : Set (GL (Fin N) k)) = L₀) :
    0 < volU μ L₀ ∧ ∀ (f : openFns d hd ρ) (v : W),
      (∀ (u : GL (Fin N) k) (hb : u ∈ unipB k (Fin N)), u ∈ L₀ → f.1.1.1 (pm k (wOpen d hd) * u) = (whitChar ψ N ⟨u, hb⟩ : ℂ) • v) →
      (∀ u ∈ unipU k d hd, u ∉ L₀ → f.1.1.1 (pm k (wOpen d hd) * u) = 0) → radInt hψ hρ μ f = (volU μ L₀ : ℂ) • v := by sorry
