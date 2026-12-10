-- Prove2me | Theorems.hex_74.hex_fc.Thm_GlobalTheory_SlopeDesc_exists_cdvr_over
-- name    : GlobalTheory.SlopeDesc.exists_cdvr_over
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:44:22.627263+00:00
-- url     : https://prove2.me/theorems/74fcfc59-9802-58ef-ab4a-d93e977ffd8c
-- title:
--   Slope Desc: exists cdvr over
-- statement:
--   The Slope Desc construction uses the exists cdvr over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L28-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L28-L77

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVFibre
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SlopeDesc
open ReciprocityTheory.ChartRestriction.G.Out
variable {C O : Type} [Field C] [CharZero C] {v : Valuation C ℝ≥0} [CommRing O] [Algebra O C]

theorem GlobalTheory.SlopeDesc.exists_cdvr_over (hv : v.Integers O) (T : CDVR) (k : T.Fr →+* C) (kO : T.V →+* O)
    (hk : ∀ a, algebraMap O C (kO a) = k (algebraMap T.V T.Fr a)) {K' : Type} [Field K'] [NumberField K']
    (s : K' →+* C) :
    ∃ (T' : CDVR) (io' : K' →+* T'.Fr) (iT : T.Fr →+* T'.Fr) (e : ℕ) (φ : T.V →+* T'.V) (k' : T'.Fr →+* C)
      (kO' : T'.V →+* O), 0 < e ∧ (∀ a, vV T'.V (iT a) = (e : ℤ) * vV T.V a) ∧ (T.FinRes → T'.FinRes) ∧
      (∀ a, algebraMap T'.V T'.Fr (φ a) = iT (algebraMap T.V T.Fr a)) ∧ (∀ a, k' (iT a) = k a) ∧
      (∀ a, k' (io' a) = s a) ∧ (∀ a, algebraMap O C (kO' a) = k' (algebraMap T'.V T'.Fr a)) := by sorry
