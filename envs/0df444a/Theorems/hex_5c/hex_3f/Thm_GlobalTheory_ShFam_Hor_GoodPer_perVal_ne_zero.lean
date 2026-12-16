-- Prove2me | Theorems.hex_5c.hex_3f.Thm_GlobalTheory_ShFam_Hor_GoodPer_perVal_ne_zero
-- name    : GlobalTheory.ShFam.Hor.GoodPer.perVal_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:48:35.027095+00:00
-- url     : https://prove2.me/theorems/5c3feb86-649e-5805-ba87-103716f2a660
-- title:
--   Good Per: per Val ne zero
-- statement:
--   The Good Per construction uses the per Val ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PerValNeZero.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PerValNeZero.lean#L106-L108

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam.Pad
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Di : Datum H}
variable (c : Coeff l) (σ : c.F →+* ℂ) (τ : E →+* ℂ) (x : Idx Dw τ → Di.La) (hm : Matrix (Idx Dw τ) (Idx Dw τ) E)
variable {c σ τ x hm}

theorem GlobalTheory.ShFam.Hor.GoodPer.perVal_ne_zero {Q : Di.La →+ (Letter Dw → ℂ)} (h : GoodPer c σ τ x hm Q) : perVal c σ τ x hm Q ≠ 0 := by sorry
