-- Prove2me | Theorems.hex_ab.hex_a5.Thm_GlobalTheory_CompHt_DualHT_exists_coords
-- name    : GlobalTheory.CompHt.DualHT.exists_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:55:25.128772+00:00
-- url     : https://prove2.me/theorems/aba5a34c-50be-5c0d-8dbc-74bba37d5783
-- title:
--   Dual HT: exists coords
-- statement:
--   The Dual HT construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLatticeSpan.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLatticeSpan.lean#L46-L52

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCharSurjectiveAndMapRangeAl
import Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpan
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.DualHT
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem GlobalTheory.CompHt.DualHT.exists_coords : ∃ (n : ℕ) (e : (Fin n → O) ≃ LieG P.Gt),
    (∀ x y, e (x + y) = lieAdd (e x) (e y)) ∧ ∀ (a : O) x, e (a • x) = AvDefs.lieScale P.Gt a (e x) := by sorry
