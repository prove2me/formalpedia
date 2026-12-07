-- Prove2me | Theorems.hex_62.hex_e9.Thm_GlobalTheory_CompanionTheory_KFin_exists_compact_iwasawa_good
-- name    : GlobalTheory.CompanionTheory.KFin.exists_compact_iwasawa_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:32:24.630359+00:00
-- url     : https://prove2.me/theorems/62e90155-c6ba-5d77-a914-60b7cd8d3cb8
-- title:
--   KFin: exists compact iwasawa good
-- statement:
--   The KFin construction uses the exists compact iwasawa good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryAdelicIwasawaCompact.lean#L58-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryAdelicIwasawaCompact.lean#L58-L164

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_2e.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBaseStatement
import Definitions.hex_d6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaxEvenAdaptedLatticeStatement
import Definitions.hex_d3.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianRingStatement
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBaseStatement
import Definitions.hex_06.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfectStatement
import Definitions.hex_35.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittFrameStatement
import Definitions.hex_7b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeMaxEvenAlmostAllStatement
import Definitions.hex_4e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerCompactStatement
import Definitions.hex_ed.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocalStatement
import Definitions.hex_a7.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolicLocalStatement
import Definitions.hex_23.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolicStatement
import Definitions.hex_42.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixMapBaseChangeStatement
import Definitions.hex_19.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixOneStatement
import Definitions.hex_a2.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeAdaptedBasisStatement
import Definitions.hex_07.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin
open GlobalTheory.CompanionTheory.KFin Filter
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.CompanionTheory.KFin.exists_compact_iwasawa_good : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∃ K : Subgroup (GAd σ J), K ≤ finPts σ J ∧ IsCompact (K : Set (GAd σ J)) ∧ (∀ g ∈ finPts σ J, ∃ p ∈ minPar σ J X, p ∈ finPts σ J ∧ ∃ k ∈ K, g = p * k) ∧ GoodPosition σ J X Y K := by sorry
