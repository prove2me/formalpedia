-- Prove2me | Theorems.hex_c4.hex_bc.Thm_Formalism_MainNotions_N_KDim_rank_le_count
-- name    : Formalism.MainNotions.N.KDim.rank_le_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:41:35.693021+00:00
-- url     : https://prove2.me/theorems/c4bc9a86-3dac-593b-9272-0bddd86f3c03
-- title:
--   KDim: rank le count
-- statement:
--   The KDim construction uses the rank le count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CohomZeroEquivContinuous.lean#L237-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CohomZeroEquivContinuous.lean#L237-L255

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Theorems.hex_a6.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_h0W

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KDim
open Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [Fintype (K →ₐ[Qp] LL)]

theorem Formalism.MainNotions.N.KDim.rank_le_count (hBK : BlochKatoDim PD LL) (hS : Splits LL (K := K) (Qp := Qp))
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [FiniteDimensional LL V] [TopologicalSpace V] [IsModuleTopology LL V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul LL V] (ρ : Representation LL G V)
    {W : Type} [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
    [FiniteDimensional LL W] [TopologicalSpace W] [IsModuleTopology LL W] [IsTopologicalAddGroup W]
    [ContinuousConstSMul LL W] (ρW : Representation LL G W)
    (hcV : ∀ x, Continuous fun g => ρ g x) (hcW : ∀ x, Continuous fun g => ρW g x)
    (hcrV : IsCrys PD ρ) (hcrW : IsCrys PD ρW) (hlowV : FilLow PD ρ) (hlowW : FilLow PD ρW)
    (hneg : ∀ τ a, a < 0 → multV PD ρ τ a = multV PD ρW τ a) (h0W : H0V ρW = ⊥)
    (hfin : FiniteDimensional LL (FiniteCohomology PD ρ)) :
    Module.rank LL (FiniteCohomology PD ρ) ≤ ((finrank LL (FiniteCohomology PD ρW) + finrank LL ↥(H0V ρ) : ℕ) : Cardinal) := by sorry
