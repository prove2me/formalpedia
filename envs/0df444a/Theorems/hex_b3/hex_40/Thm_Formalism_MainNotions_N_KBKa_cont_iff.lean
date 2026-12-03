-- Prove2me | Theorems.hex_b3.hex_40.Thm_Formalism_MainNotions_N_KBKa_cont_iff
-- name    : Formalism.MainNotions.N.KBKa.cont_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:41:02.586154+00:00
-- url     : https://prove2.me/theorems/b340a8aa-8f9b-5752-86a1-b1cd50906f68
-- title:
--   KBKa: cont iff
-- statement:
--   The KBKa construction uses the cont iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L105-L110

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

theorem Formalism.MainNotions.N.KBKa.cont_iff {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [t : TopologicalSpace V]
    (h : TopMatch e V) {X : Type} [TopologicalSpace X] (f : X → V) :
    @Continuous X (TrV e V) _ (instTop e) f ↔ Continuous f := by sorry
