-- Prove2me | Theorems.hex_65.hex_87.Thm_GlobalTheory_ShFam_HodgeSeq_goodPer_of_basis
-- name    : GlobalTheory.ShFam.HodgeSeq.goodPer_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:34:46.580015+00:00
-- url     : https://prove2.me/theorems/6587d7ab-51d7-51ac-a26c-3648d9d3f3bd
-- title:
--   Hodge Seq: good Per of basis
-- statement:
--   The Hodge Seq construction uses the good Per of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLinearAlgebraHodgeSequenceExact.lean#L189-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLinearAlgebraHodgeSequenceExact.lean#L189-L219

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_3b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsEigAtIffOfIsDerivAt0
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HodgeSeq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H}

theorem GlobalTheory.ShFam.HodgeSeq.goodPer_of_basis (c : Coeff l) (σ : c.F →+* ℂ) (τ : E →+* ℂ) (Di : Datum H) {g : ℕ} (e : Fin g ≃ Letter Dw)
    (Q : Di.La →+ (Letter Dw → ℂ)) (P : Di.La →+ (Fin g → ℂ)) (W : Letter Dw → Fin g → ℂ)
    (hP : IsPeriod Di (fun j => Formalism.L2.PjFree.relab c σ (e j).1) P) (hW : LinearIndependent ℂ W)
    (hsupp : ∀ z j, W z j ≠ 0 → (e j).1 = z.1) (hPQ : ∀ v, P v = ∑ z, Q v z • W z)
    {x : Idx Dw τ → Di.La} {hm : Matrix (Idx Dw τ) (Idx Dw τ) E} (hx : IsPerBasis Di x hm) : GoodPer c σ τ x hm Q := by sorry
