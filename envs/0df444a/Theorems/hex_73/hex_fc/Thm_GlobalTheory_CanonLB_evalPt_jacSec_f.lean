-- Prove2me | Theorems.hex_73.hex_fc.Thm_GlobalTheory_CanonLB_evalPt_jacSec_f
-- name    : GlobalTheory.CanonLB.evalPt_jacSec_f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:44:09.870993+00:00
-- url     : https://prove2.me/theorems/73fc9110-87b4-5881-b3e3-374f156e4a71
-- title:
--   Canon LB: eval Pt jac Sec f
-- statement:
--   The Canon LB construction uses the eval Pt jac Sec f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsUnitMkOfFormallyUnramified.lean#L805-L819
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsUnitMkOfFormallyUnramified.lean#L805-L819

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L : LB Y}
  {V : Y.Opens}

theorem GlobalTheory.CanonLB.evalPt_jacSec_f {F : Type} [CommRing F] (s : Fin (D + 1) → LB.Sec L) (y : Sp F ⟶ Y)
    (hs : ∀ a : Fin D, VanishesAlong (s a.succ) y) (c : (K.adj L (D + 1)).ι)
    (hc : ⊤ ≤ y ⁻¹ᵁ (K.adj L (D + 1)).U c) (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U c.1)
    (hj : ⊤ ≤ y ⁻¹ᵁ L.U (c.2 PUnit.unit)) :
    evalPt y _ hc ((K.jacSec s).f c) =
      evalPt y _ hj ((s 0).f (c.2 PUnit.unit)) * K.jacVal (fun a => s a.succ) y _ _ hi hj := by sorry
