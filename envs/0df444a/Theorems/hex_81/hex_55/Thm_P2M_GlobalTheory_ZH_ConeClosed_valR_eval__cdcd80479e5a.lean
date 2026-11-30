-- Prove2me | Theorems.hex_81.hex_55.Thm_P2M_GlobalTheory_ZH_ConeClosed_valR_eval__cdcd80479e5a
-- name    : P2M_GlobalTheory_ZH_ConeClosed_valR_eval__cdcd80479e5a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:24.315832+00:00
-- url     : https://prove2.me/theorems/81555564-d089-5002-96f0-30a50b191ed1
-- title:
--   P2 M Global Theory ZH Cone Closed val R eval  cdcd80479e5a: P2 M Global Theory ZH Cone Closed val R eval  cdcd80479e5a
-- statement:
--   The P2 M Global Theory ZH Cone Closed val R eval  cdcd80479e5a construction uses the P2 M Global Theory ZH Cone Closed val R eval  cdcd80479e5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomogenisation.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomogenisation.lean#L52-L63

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_53.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomogenisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ConeClosed

theorem P2M_GlobalTheory_ZH_ConeClosed_valR_eval__cdcd80479e5a {k J : Type} [CommRing k] {X : Scheme.{0}} (p : X ⟶ Sp k) {U : X.Opens}
    (x : Sp k ⟶ X) (hp : x ≫ p = 𝟙 _) (hx : ⊤ ≤ x ⁻¹ᵁ U) (r : J → Γ(X, U)) (P : MvPolynomial J k) :
    GlobalTheory.ZH.valR x U (MvPolynomial.eval₂Hom (constHom p U) r P) =
      MvPolynomial.eval (fun j => GlobalTheory.ZH.valR x U (r j)) P := by sorry

alias «GlobalTheory».«ZH».«ConeClosed».«valR_eval₂» := P2M_GlobalTheory_ZH_ConeClosed_valR_eval__cdcd80479e5a
