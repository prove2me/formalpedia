-- Prove2me | Theorems.hex_a4.hex_3e.Thm_GlobalTheory_SlopeDesc_natCast_mem_iff
-- name    : GlobalTheory.SlopeDesc.natCast_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:24:28.915742+00:00
-- url     : https://prove2.me/theorems/a43ea1ff-6830-51dc-9aa4-5a15d96b6697
-- title:
--   Slope Desc: nat Cast mem iff
-- statement:
--   The Slope Desc construction uses the nat Cast mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L81-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L81-L92

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVFibre
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_d7.hex_d1.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_natCast_mem_iff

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
variable {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)}

theorem GlobalTheory.SlopeDesc.natCast_mem_iff {T : CDVR} {io : K →+* T.Fr} {e : ℕ} (ho : OverLa la T.V io e) {q : ℕ} (hq : q ≠ 0) :
    ((q : 𝓞 K) ∈ la.asIdeal ↔ 0 < vV T.V (q : T.Fr)) ∧ (0 < vV T.V (q : T.Fr) → 0 < vLa la (q : K)) := by sorry
