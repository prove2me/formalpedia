-- Prove2me | Theorems.hex_b0.hex_e6.Thm_GlobalTheory_CompanionTheory_RapidDecay_rapid_decrease
-- name    : GlobalTheory.CompanionTheory.RapidDecay.rapid_decrease
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:56:33.690393+00:00
-- url     : https://prove2.me/theorems/b0e6a10e-eb20-529e-8705-a8fa4e385609
-- title:
--   Rapid Decay: rapid decrease
-- statement:
--   The Rapid Decay construction uses the rapid decrease property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormRapidDecay.lean#L85-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormRapidDecay.lean#L85-L125

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_2f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodFunctionLineDerivativeStatement
import Definitions.hex_f1.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelSetUniformSmoothBoundStatement
import Definitions.hex_94.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmallStatement
import Definitions.hex_b8.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBoundStatement
import Definitions.hex_be.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundSiegelTorusStatement
import Definitions.hex_bc.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecay
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RapidDecay

theorem GlobalTheory.CompanionTheory.RapidDecay.rapid_decrease : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ (K : Subgroup (GAd σ J)) (Ω : Set (GAd σ J)) (c : ℝ), IsCompact (K : Set (GAd σ J)) → IsCompact Ω → Ω ⊆ minParOne σ J X → 0 < c → ∀ φ : GAd σ J → ℂ, IsSmoothModerate σ J φ → IsCuspidal σ J φ → ∀ N : ℕ, ∃ C : ℝ, ∀ g ∈ siegelSet σ J X Y Ω c K, ‖φ g‖ * (height σ J g : ℝ) ^ N ≤ C := by sorry
