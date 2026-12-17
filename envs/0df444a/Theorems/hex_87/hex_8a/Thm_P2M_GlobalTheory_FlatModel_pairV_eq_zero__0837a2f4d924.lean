-- Prove2me | Theorems.hex_87.hex_8a.Thm_P2M_GlobalTheory_FlatModel_pairV_eq_zero__0837a2f4d924
-- name    : P2M_GlobalTheory_FlatModel_pairV_eq_zero__0837a2f4d924
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:05.952623+00:00
-- url     : https://prove2.me/theorems/878a5738-44ef-5260-821d-91adb2537925
-- title:
--   P2 M Global Theory Flat Model pair V eq zero  0837a2f4d924: P2 M Global Theory Flat Model pair V eq zero  0837a2f4d924
-- statement:
--   The P2 M Global Theory Flat Model pair V eq zero  0837a2f4d924 construction uses the P2 M Global Theory Flat Model pair V eq zero  0837a2f4d924 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValueStatementHolds.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValueStatementHolds.lean#L62-L68

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_9c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluckerMinorsProportionalStatement
import Definitions.hex_0f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorOfIntegralMatrixStatement
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHolds
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] [StarRing (𝓞 E)] (P : PtP E p)
omit [NumberField E]

theorem P2M_GlobalTheory_FlatModel_pairV_eq_zero__0837a2f4d924 {χ χ' : 𝓞 E →+* ℂ_[p]} {w x : P.V} (hw : w ∈ EigenSplit.eigenSub P.actV χ)
    (hx : x ∈ EigenSplit.eigenSub P.actV χ') {a : 𝓞 E} (ha : χ a ≠ χ' (star a)) :
    P.pairV w x = 0 := by sorry

alias «GlobalTheory».«FlatModel».«pairV_eq_zero'» := P2M_GlobalTheory_FlatModel_pairV_eq_zero__0837a2f4d924
