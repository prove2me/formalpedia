-- Prove2me | Theorems.hex_70.hex_13.Thm_GlobalTheory_CompanionTheory_RapidDecay_NearCusp_conj_mem_nhds
-- name    : GlobalTheory.CompanionTheory.RapidDecay.NearCusp.conj_mem_nhds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:08:17.040362+00:00
-- url     : https://prove2.me/theorems/70136466-f9f9-5f55-bf03-37ac3e0d2623
-- title:
--   Near Cusp: conj mem nhds
-- statement:
--   The Near Cusp construction uses the conj mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelDomainOpenSubgroupBound.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelDomainOpenSubgroupBound.lean#L19-L26

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_3d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicMemPartialFlagStatement
import Definitions.hex_fd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalCompactFundamentalDomainStatement
import Definitions.hex_06.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBoundedStatement
import Definitions.hex_50.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicUnitaryEveryPointHasCuspScale
import Definitions.hex_5d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RapidDecay GlobalTheory.CompanionTheory.RapidDecay.NearCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.CompanionTheory.RapidDecay.NearCusp.conj_mem_nhds {C : Set (GFin σ J)} (hC : IsCompact C) {V : Set (GFin σ J)} (hV : V ∈ 𝓝 (1 : GFin σ J)) :
    {x : GFin σ J | ∀ h ∈ C, h⁻¹ * x * h ∈ V} ∈ 𝓝 (1 : GFin σ J) := by sorry
