-- Prove2me | Theorems.hex_5b.hex_fa.Thm_GlobalTheory_CompanionTheory_RelSym_core
-- name    : GlobalTheory.CompanionTheory.RelSym.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:02:52.208851+00:00
-- url     : https://prove2.me/theorems/5bfaadfd-0441-5220-bb53-85de2cae7538
-- title:
--   Rel Sym: core
-- statement:
--   The Rel Sym construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L189-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L189-L307

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem GlobalTheory.CompanionTheory.RelSym.core {p : ℕ} (hp : p.Prime) (K I P kx ky : Subgroup G) [K.Normal] [I.Normal] [P.Normal]
    [kx.Normal] [ky.Normal] (hKI : K ≤ I) (hPI : P ≤ I) (hfin : K.relIndex I ≠ 0) (ψ t : G)
    (hψ : ∀ g : G, ∃ n : ℤ, g * ψ ^ n ∈ I) (ht : I ≤ Subgroup.zpowers t ⊔ (P ⊔ K))
    (hpK : ∀ g ∈ P, ∃ k : ℕ, g ^ p ^ k ∈ K) (hKy : K ≤ ky)
    (Sb : Subgroup G → Prop) (h0 : Sb ⊤)
    (step : ∀ U V : Subgroup G, Sb V → U ≤ V → ⁅V, V⁆ ≤ U → U.relIndex V ≠ 0 → K ≤ U → Sb U)
    (hrel : ∀ V, Sb V → ⁅V, V⁆ ≤ ky → ∀ g ∈ V, g ∈ kx → g ∈ ky)
    (hx : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ kx) : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ ky := by sorry
