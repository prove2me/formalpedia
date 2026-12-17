-- Prove2me | Theorems.hex_5d.hex_a8.Thm_GlobalTheory_LieFilt_bijective_sum_of_eigBases
-- name    : GlobalTheory.LieFilt.bijective_sum_of_eigBases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:53:14.188699+00:00
-- url     : https://prove2.me/theorems/5da8c72f-ec1f-5f52-86e2-91e1530513a9
-- title:
--   Lie Filt: bijective sum of eig Bases
-- statement:
--   The Lie Filt construction uses the bijective sum of eig Bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalChartFrameValue.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalChartFrameValue.lean#L25-L46

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_b7.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeB
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartFrameValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
open ReciprocityTheory.ChartRestriction.G.PullbackSections
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFilt
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.LieFilt.bijective_sum_of_eigBases {E F K M : Type} [Field E] [NumberField E] [Field F] [CharZero F] [CommRing K]
    [Algebra F K] [AddCommGroup M] [Module K M] (j : F →+* ℂ) (χ : (E →+* ℂ) → (𝓞 E →+* F))
    (hχ : ∀ τ a, j (χ τ a) = τ (a : E)) (ρ : 𝓞 E →+* Module.End K M) {r : (E →+* ℂ) → ℕ}
    (U : ∀ τ, Fin (r τ) → M) (hU : ∀ τ i, IsEigV ρ (χ τ) (U τ i))
    (hb : ∀ τ w, IsEigV ρ (χ τ) w → ∃! a : Fin (r τ) → K, w = ∑ i, a i • U τ i) :
    Function.Bijective fun a : (Σ τ, Fin (r τ)) → K => ∑ s, a s • U s.1 s.2 := by sorry
