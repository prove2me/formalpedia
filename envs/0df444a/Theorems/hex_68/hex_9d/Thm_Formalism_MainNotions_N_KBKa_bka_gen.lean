-- Prove2me | Theorems.hex_68.hex_9d.Thm_Formalism_MainNotions_N_KBKa_bka_gen
-- name    : Formalism.MainNotions.N.KBKa.bka_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:41:04.665157+00:00
-- url     : https://prove2.me/theorems/689d89c1-2d5a-548b-83fc-02693cde9006
-- title:
--   KBKa: bka gen
-- statement:
--   The KBKa construction uses the bka gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L432-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L432-L476

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]
  [ContinuousSMul O (FractionRing O)]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {VT VT' : Type}
  [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT] [ContinuousSMul O VT]
  [Module (FractionRing O) VT] [IsScalarTower O (FractionRing O) VT]
  [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT'] [ContinuousSMul O VT']
  [Module (FractionRing O) VT'] [IsScalarTower O (FractionRing O) VT']
  (Dat : LatData O Γ VT VT')
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
  {Qp : Type} [Field Qp] [Algebra Qp LL]
  {OL : Type} [CommRing OL] [Algebra OL LL]
  {G : Type} [Group G] [TopologicalSpace G] (ι : G →* Γ)
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)

theorem Formalism.MainNotions.N.KBKa.bka_gen [Module (FractionRing O) (H1 Dat.ρT)] [IsScalarTower O (FractionRing O) (H1 Dat.ρT)]
    [Module (FractionRing O) (H1 Dat.ρT')] [IsScalarTower O (FractionRing O) (H1 Dat.ρT')]
    (hbk : Formalism.MainNotions.LargeLevelLemmas.bkAAt PD LL OL) (hreal : Formalism.RepresentationBoundsCohomology.FIN.RealLat Dat) (hι : IotaHomeo ι)
    (hK : HomeoK e) (ht : TopMatch e VT) (ht' : TopMatch e VT') (hcyc : CycMatch Dat e ι PD)
    (hdr : IsDR PD (repL e Dat.ρT ι))
    (Z : Submodule (FractionRing O) (Γ → VT)) (Z' : Submodule (FractionRing O) (Γ → VT'))
    (hZ : Z = finZ e PD Dat.ρT ι) (hZ' : Z' = finZ e PD Dat.ρT' ι) (a : H1 Dat.ρT) :
    a ∈ Submodule.span (FractionRing O) (clsSet Dat.ρT Z : Set (H1 Dat.ρT)) ↔
      ∀ b ∈ Submodule.span (FractionRing O) (clsSet Dat.ρT' Z' : Set (H1 Dat.ρT')),
        ReciprocityTheory.ChartRestriction.T2.cupFG Dat a b = 0 := by sorry
