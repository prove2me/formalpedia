-- Prove2me | Theorems.hex_87.hex_d7.Thm_GlobalTheory_ExpTan_isDerivAt_add
-- name    : GlobalTheory.ExpTan.isDerivAt_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:59.447989+00:00
-- url     : https://prove2.me/theorems/87d7c753-edce-5c7f-a610-628a0d5e954d
-- title:
--   Exp Tan: is Deriv At add
-- statement:
--   The Exp Tan construction uses the is Deriv At add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L46-L57

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {X : Scheme.{0}}
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp ℂ ⟶ S} {e : V → (Over.mk y ⟶ G)}

theorem GlobalTheory.ExpTan.isDerivAt_add (he : ∀ z w, e (z + w) = e z * e w) (hol : HolAt (fun z => (e z).left) 0)
    {s : Sp (DualNumber ℂ) ⟶ S} (hs : s = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ y) {v v' : Over.mk s ⟶ G} {w w' : V}
    (h : IsDerivAt (fun z => (e z).left) 0 w v.left) (h' : IsDerivAt (fun z => (e z).left) 0 w' v'.left) :
    IsDerivAt (fun z => (e z).left) 0 (w + w') (v * v').left := by sorry
