-- Prove2me | Theorems.hex_c0.hex_b8.Thm_GlobalTheory_PolFan_OrbMark_exists_face_coord_of_linearOn
-- name    : GlobalTheory.PolFan.OrbMark.exists_face_coord_of_linearOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:23:28.525293+00:00
-- url     : https://prove2.me/theorems/c0b860aa-6fbf-59a5-8533-6cf8112de0ff
-- title:
--   Orb Mark: exists face coord of linear On
-- statement:
--   The Orb Mark construction uses the exists face coord of linear On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellRayInConeOfMarkedFormPieces.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellRayInConeOfMarkedFormPieces.lean#L17-L41

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersAutCommHostConjugationStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjectiveStatement
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalPullSemilinearOfIsTwInv
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfLinearPieceThroughCellPointStatement
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_eb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellRayInConeOfMarkedFormPieces
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark

theorem GlobalTheory.PolFan.OrbMark.exists_face_coord_of_linearOn {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X]
    [Module O X] [Module.Finite O X] {m k : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : IsCell bar φ γ)
    (hind : LinearIndependent ℤ γ) {e : Fin k → LinearMap.BilinForm ℤ X} (hem : ∀ i, e i ∈ balForms bar X)
    (hen : ∀ i y, 0 ≤ e i y y) (hel : φ.LinearOn e) {v : LinearMap.BilinForm ℤ X} {t : Fin m → ℝ} {b : Fin k → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hb : ∀ i, 0 < b i) (hvt : toReal v = ∑ i, t i • toReal (γ i))
    (hvb : toReal v = ∑ i, b i • toReal (e i)) (j : Fin k) :
    ∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, t i = 0 → a i = 0) ∧ toReal (e j) = ∑ i, a i • toReal (γ i) := by sorry
