-- Prove2me | Theorems.hex_8f.hex_f0.Thm_Formalism_MainNotions_N_KBKa_sub_mem_of_mk_eq
-- name    : Formalism.MainNotions.N.KBKa.sub_mem_of_mk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:41:03.637829+00:00
-- url     : https://prove2.me/theorems/8ff0f6ed-b419-5b17-b727-55389199b974
-- title:
--   KBKa: sub mem of mk eq
-- statement:
--   The KBKa construction uses the sub mem of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L150-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L150-L158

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
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]

theorem Formalism.MainNotions.N.KBKa.sub_mem_of_mk_eq (ρ : Representation O Γ V) (Z : Submodule (FractionRing O) (Γ → V))
    (hB : ∀ x, d0 ρ x ∈ Z) (c c' : Z1 ρ)
    (h : Submodule.mkQ ((B1 ρ).comap (Z1 ρ).subtype) c = Submodule.mkQ _ c') :
    (c : Γ → V) - c' ∈ Z := by sorry
