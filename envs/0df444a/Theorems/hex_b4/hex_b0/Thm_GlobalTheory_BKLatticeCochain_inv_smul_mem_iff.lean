-- Prove2me | Theorems.hex_b4.hex_b0.Thm_GlobalTheory_BKLatticeCochain_inv_smul_mem_iff
-- name    : GlobalTheory.BKLatticeCochain.inv_smul_mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:26:20.566301+00:00
-- url     : https://prove2.me/theorems/b4b0990e-5049-54fd-9ef6-1ad86ca4f48d
-- title:
--   BKLattice Cochain: inv smul mem iff
-- statement:
--   The BKLattice Cochain construction uses the inv smul mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftBlochKatoCocycleIffOrthogonalLattice.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftBlochKatoCocycleIffOrthogonalLattice.lean#L67-L76

import Mathlib
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BKLatticeCochain
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions TensorProduct Matrix
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] {r : ℕ}

theorem GlobalTheory.BKLatticeCochain.inv_smul_mem_iff [IsDomain O] [IsDiscreteValuationRing O] (hinj : Function.Injective (algebraMap O LL))
    {ϖ : O} (hϖ : Irreducible ϖ) (u : Fin r → O) :
    (algebraMap O LL ϖ)⁻¹ • incl LL u ∈ LinearMap.range (incl (O := O) LL) ↔
      ∀ a, u a ∈ IsLocalRing.maximalIdeal O := by sorry
