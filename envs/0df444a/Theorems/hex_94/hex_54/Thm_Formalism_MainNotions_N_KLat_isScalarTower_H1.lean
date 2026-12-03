-- Prove2me | Theorems.hex_94.hex_54.Thm_Formalism_MainNotions_N_KLat_isScalarTower_H1
-- name    : Formalism.MainNotions.N.KLat.isScalarTower_H1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:05.882188+00:00
-- url     : https://prove2.me/theorems/9454ab6b-b67a-5f50-be01-de9f1526ae85
-- title:
--   KLat: is Scalar Tower H1
-- statement:
--   The KLat construction uses the is Scalar Tower H1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L517-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L517-L529

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [TopologicalSpace O] [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  (ρ : Representation O Γ V) (hcs : ContinuousConstSMul (FractionRing O) V)
  (hρ : ∀ g (c : FractionRing O) v, ρ g (c • v) = c • ρ g v)

theorem Formalism.MainNotions.N.KLat.isScalarTower_H1 :
    @IsScalarTower O (FractionRing O) (H1 ρ) _ (moduleH1FractionField ρ hcs hρ).toSMul _ := by sorry
