-- Prove2me | Theorems.hex_a7.hex_55.Thm_UpperTheory_V_Loc_tateRat
-- name    : UpperTheory.V.Loc.tateRat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:17:12.038523+00:00
-- url     : https://prove2.me/theorems/a755a54e-d945-5df1-b19d-1255515c4a8c
-- title:
--   Loc: tate Rat
-- statement:
--   The Loc construction uses the tate Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TateRat.lean#L117-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TateRat.lean#L117-L144

import Definitions.hex_54.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteLevelCyclotomicOfOpenEmbedding
import Definitions.hex_90.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_NonemptyCohomologyRestrictScalarsLinearEquiv
import Definitions.hex_b4.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteLevelOfFiniteLevelMod
import Definitions.hex_ad.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LatticeCochainsFinGenOfFinLevel
import Definitions.hex_f6.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LatticeCohomologyFiniteAndGrowthOfFinGen
import Definitions.hex_ba.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsInvariantLatticeOpenEmbedding
import Definitions.hex_68.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RankCohomologyRationalEqRankLattice
import Definitions.hex_6f.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CardQuotientPowSubmoduleGrowsFinrank
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CardCoinvariantsModPowEqModPowCoinvariants
import Definitions.hex_44.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FinrankCoinvariantsEqFinrankLatticeCoinvariants
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_71.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.V.Loc.tateRat :
    LocalPublishedTheorems → ∀ {v l : ℕ} [Fact v.Prime] [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ v) (hφ : IsOpenEmbedding φ) {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] {V : Type} [AddCommGroup V] [Module E V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] E V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul E V] (ρ : Representation E G V), ContAction ρ → Module.Finite E (H1 ρ) ∧ Module.Finite E (H2 ρ) ∧ finrank E (H1 ρ) = finrank E ↥(H0 ρ) + finrank E (H2 ρ) + (if v = l then φ.range.index * finrank E V else 0) ∧ finrank E (H2 ρ) = finrank E ↥(H0dual ((cycA v l E).comp φ) ρ) := by sorry
