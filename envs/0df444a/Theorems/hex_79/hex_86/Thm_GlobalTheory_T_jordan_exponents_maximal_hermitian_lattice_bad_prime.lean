-- Prove2me | Theorems.hex_79.hex_86.Thm_GlobalTheory_T_jordan_exponents_maximal_hermitian_lattice_bad_prime
-- name    : GlobalTheory.T.jordan_exponents_maximal_hermitian_lattice_bad_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:21:20.780549+00:00
-- url     : https://prove2.me/theorems/7986651e-a732-504b-b75b-c547c9b334b6
-- title:
--   T: jordan exponents maximal hermitian lattice bad prime
-- statement:
--   The T construction uses the jordan exponents maximal hermitian lattice bad prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/JordanExponentsMaximalHermitianLatticeBadPrimeStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/JordanExponentsMaximalHermitianLatticeBadPrimeStatement.lean#L13-L14

import Mathlib
import Definitions.hex_01.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JordanExponentsMaximalHermitianLatticeBadPrime
import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_df.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlphaDiscriminantHolds
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JordanExponentsMaximalHermitianLatticeBadPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jordan_exponents_maximal_hermitian_lattice_bad_prime : ∀ (K F V : Type) [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V], IsCMUnram K → IsFixF K F → ∀ h : V →ₗ⋆[K] V →ₗ[K] K, h.IsSymm → IsTotPosDef h → ∀ M : Submodule (𝓞 K) V, IsMaxLat h M → ∀ P ∈ badP h M, ∀ (b : Fin (Module.finrank K (⊤ : Submodule K V)) → V) (a : Fin (Module.finrank K (⊤ : Submodule K V)) → 𝓞 F), IsJordanIn h ⊤ M (P.comap (algebraMap (𝓞 F) (𝓞 K))) b a → ∃ i, vF (P.comap (algebraMap (𝓞 F) (𝓞 K))) (a i) = 1 ∧ ∀ j, j ≠ i → vF (P.comap (algebraMap (𝓞 F) (𝓞 K))) (a j) = 0 := by sorry
