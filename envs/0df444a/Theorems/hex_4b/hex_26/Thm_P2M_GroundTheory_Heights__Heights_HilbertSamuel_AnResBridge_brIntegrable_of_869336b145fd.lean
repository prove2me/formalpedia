-- Prove2me | Theorems.hex_4b.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_of_869336b145fd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_of_869336b145fd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:32.189019+00:00
-- url     : https://prove2.me/theorems/4b26372a-8e61-59a6-9e45-d78b404ecef5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable of 869336b145fd: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable of 869336b145fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable of 869336b145fd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable of 869336b145fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeIntegrable.lean#L20-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeIntegrable.lean#L20-L80

import Mathlib
import Definitions.hex_4e.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeJ
import Definitions.hex_a4.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeE
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_5a.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeAnalytic
import Definitions.hex_e9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeIntegrable
import Theorems.hex_f0.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_of_869336b145fd (hLA : LogAbsLocIntStatement) (R : AnRes P J e)
    (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι) (hL : ∀ j, IsSmoothHerm (L j))
    (hA : IsSmoothHerm A) (hs : IsSectionOn P A s) :
    MIntegrable R.A (fun j => potOf R (L j)) (fun x => logNorm A s (R.lift x x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«brIntegrable_of» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_of_869336b145fd
