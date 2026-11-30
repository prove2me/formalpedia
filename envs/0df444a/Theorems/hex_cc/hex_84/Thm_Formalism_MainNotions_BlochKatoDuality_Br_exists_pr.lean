-- Prove2me | Theorems.hex_cc.hex_84.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_pr
-- name    : Formalism.MainNotions.BlochKatoDuality.Br.exists_pr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:36:25.066693+00:00
-- url     : https://prove2.me/theorems/cc847ed2-820e-4072-8189-9dbb48772053
-- title:
--   Br: exists pr
-- statement:
--   The Br construction uses the exists pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L733-L775
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L733-L775

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
variable {A A' : GRep G Qp LL O}

theorem Formalism.MainNotions.BlochKatoDuality.Br.exists_pr (hopen : IsOpen (Set.range (algebraMap O LL))) {A A' : GRep G Qp LL O}
    {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ} {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL}
    (hd : IsDualLat1 PD LA LA' P) (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (hL1 : L1.T = OL O LL) :
    ∃ pr : ↥(divisibleCocycles LA') →ₗ[O] LatticeCohomology LA →ₗ[O] ReciprocityTheory.Def.H2 (repD L1) ⊤,
      ∀ (c : ↥(divisibleCocycles LA')) (d : ↥(latticeCocycles LA)), pr c (Submodule.Quotient.mk d) = 0 ↔
        CobO PD L1 (cupLD LA' P (d : G → A.V) (c : G → A'.V ⧸ LA'.T)) := by sorry
