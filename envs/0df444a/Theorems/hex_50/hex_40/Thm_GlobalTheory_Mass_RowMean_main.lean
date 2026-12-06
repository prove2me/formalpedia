-- Prove2me | Theorems.hex_50.hex_40.Thm_GlobalTheory_Mass_RowMean_main
-- name    : GlobalTheory.Mass.RowMean.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:23:03.880988+00:00
-- url     : https://prove2.me/theorems/50407a8f-c125-5d49-944c-9a18c82c1ced
-- title:
--   Row Mean: main
-- statement:
--   The Row Mean construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbSumFibreEquiv.lean#L684-L727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbSumFibreEquiv.lean#L684-L727

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_88.hex_b2.Thm_GlobalTheory_Mass_OrbTransport_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_Mass_StabSplit_main
import Theorems.hex_f2.hex_d1.Thm_GlobalTheory_Mass_Transp_main
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_VectorInclusion_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowMean
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical

theorem GlobalTheory.Mass.RowMean.main : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), Formalism.HermitianLatticesTheory.IsCMUnram K → h.IsSymm → ∀ (T : ℕ) (z : V) (U : Submodule K V), T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → h z z = -(T : K) → U = GlobalTheory.Mass.perp h (Submodule.span K {z}) → GlobalTheory.Mass.PD (GlobalTheory.Mass.hRes h U) → ∀ L₀ : Submodule (𝓞 K) U, GlobalTheory.Mass.IsIntLat (GlobalTheory.Mass.hRes h U) L₀ → Nonempty ((↥(Formalism.HermitianLatticesTheory.dual (GlobalTheory.Mass.hRes h U) L₀) ⧸ L₀.comap (Formalism.HermitianLatticesTheory.dual (GlobalTheory.Mass.hRes h U) L₀).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → ∀ φ : Submodule (𝓞 K) U → ℝ≥0∞, (∀ (s : Formalism.HermitianLatticesTheory.isom (GlobalTheory.Mass.hRes h U)) (M : Submodule (𝓞 K) U), φ (s • M) = φ M) → GlobalTheory.Mass.orbSum (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom h) z) {L : Submodule (𝓞 K) V | Submodule.IsLattice K L ∧ Formalism.HermitianLatticesTheory.IsUnimodular h L ∧ (∀ t : K, t • z ∈ L ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧ GlobalTheory.Mass.latIn U L ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.Mass.hRes h U) L₀} (fun L => φ (GlobalTheory.Mass.latIn U L)) = ((T - 1 : ℕ) : ℝ≥0∞) ^ Formalism.HermitianLatticesTheory.fDeg K * GlobalTheory.Mass.orbSum (Formalism.HermitianLatticesTheory.isom (GlobalTheory.Mass.hRes h U)) (Formalism.HermitianLatticesTheory.genus (GlobalTheory.Mass.hRes h U) L₀) φ := by sorry
