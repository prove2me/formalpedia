-- Prove2me | Theorems.hex_b9.hex_d3.Thm_GlobalTheory_DegCnt_PrimGenus_main
-- name    : GlobalTheory.DegCnt.PrimGenus.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:10.800479+00:00
-- url     : https://prove2.me/theorems/b9d35a52-91ea-561d-8c9b-d9b0e842af04
-- title:
--   Prim Genus: main
-- statement:
--   The Prim Genus construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanPrimitiveSublatticesGenusDefiniteLattice.lean#L158-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanPrimitiveSublatticesGenusDefiniteLattice.lean#L158-L198

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenusStatement
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusCyclicDiscriminantSplitPrimeStatement
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBoundStatement
import Definitions.hex_24.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularHermitianMassMulLeMassStatement
import Definitions.hex_60.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisTail
import Definitions.hex_31.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLattice
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_Mass_CyclicDisc_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_04.hex_82.Thm_GlobalTheory_Mass_FewOrbits_main
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_e1.hex_ac.Thm_GlobalTheory_Mass_Glue_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_88.hex_b2.Thm_GlobalTheory_Mass_OrbTransport_main
import Theorems.hex_b8.hex_90.Thm_GlobalTheory_Mass_PrimDisc_main
import Theorems.hex_5d.hex_92.Thm_GlobalTheory_Mass_PrimMean_main
import Theorems.hex_e6.hex_81.Thm_GlobalTheory_Mass_PrimMove_main
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_Mass_SameBad_main
import Theorems.hex_a8.hex_9d.Thm_GlobalTheory_Mass_SpaceMass_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_Mass_StabSplit_main
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_59.hex_77.Thm_GlobalTheory_MaxLatLam_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_f8.hex_72.Thm_GlobalTheory_OrthoMass_main
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_SublatCount_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PrimGenus

theorem GlobalTheory.DegCnt.PrimGenus.main : GlobalTheory.Mass.MaxMass → Formalism.HermitianLatticesTheory.SiegelMassRatio → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → HasOrtho K → 1 ≤ Formalism.HermitianLatticesTheory.vInv K → GlobalTheory.Mass.PD H.B.flip → 3 ≤ (Module.finrank K V) → ∀ (T : ℕ) (L₀ : Submodule (𝓞 K) V) (Mb : ℝ), T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → GlobalTheory.Mass.IsIntLat H.B.flip L₀ → Nonempty ((↥(Formalism.HermitianLatticesTheory.dual H.B.flip L₀) ⧸ L₀.comap (Formalism.HermitianLatticesTheory.dual H.B.flip L₀).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → Mb = (20 * ((Formalism.HermitianLatticesTheory.fDeg K) : ℝ) * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ 2) ^ (2 * ((Formalism.HermitianLatticesTheory.fDeg K) : ℝ) * (6 + cf K)) → ∀ D₀ : ℝ, D₀ = (T : ℝ) ^ (2 * (Formalism.HermitianLatticesTheory.fDeg K)) → ∀ s n : ℕ, 1 ≤ s → s < (Module.finrank K V) → 1 ≤ n → GlobalTheory.Mass.orbSum (Formalism.HermitianLatticesTheory.isom H.B.flip) (Formalism.HermitianLatticesTheory.genus H.B.flip L₀) (fun L => (((GlobalTheory.Mass.primSp H.B.flip L ((Module.finrank K V) - s) n).encard : ℕ∞) : ℝ≥0∞)) ≤ ENNReal.ofReal (Formalism.HermitianLatticesTheory.mass H.B.flip L₀ * (Mb * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ (Formalism.HermitianLatticesTheory.fDeg K) * 16 ^ (s * (Module.finrank K V) * (Formalism.HermitianLatticesTheory.fDeg K))) * ((n : ℝ) / D₀) ^ (((Module.finrank K V) : ℝ) / 2) * ((n : ℝ) * D₀) ^ (5 * (s : ℝ) + 5 + 2 * cf K)) := by sorry
