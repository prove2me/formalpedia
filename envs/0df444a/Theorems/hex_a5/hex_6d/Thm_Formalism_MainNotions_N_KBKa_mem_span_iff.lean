-- Prove2me | Theorems.hex_a5.hex_6d.Thm_Formalism_MainNotions_N_KBKa_mem_span_iff
-- name    : Formalism.MainNotions.N.KBKa.mem_span_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:41:17.825128+00:00
-- url     : https://prove2.me/theorems/a56dc3ea-7ef1-52c5-b30d-71018c389f14
-- title:
--   KBKa: mem span iff
-- statement:
--   The KBKa construction uses the mem span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L186-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L186-L222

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

theorem Formalism.MainNotions.N.KBKa.mem_span_iff (ρ : Representation O Γ V) [ContinuousConstSMul (FractionRing O) V]
    [Module (FractionRing O) (H1 ρ)] [IsScalarTower O (FractionRing O) (H1 ρ)]
    (Z : Submodule (FractionRing O) (Γ → V)) (hB : ∀ x, d0 ρ x ∈ Z) (c : Z1 ρ) :
    Submodule.mkQ ((B1 ρ).comap (Z1 ρ).subtype) c ∈
      Submodule.span (FractionRing O) (clsSet ρ Z : Set (H1 ρ)) ↔ (c : Γ → V) ∈ Z := by sorry
