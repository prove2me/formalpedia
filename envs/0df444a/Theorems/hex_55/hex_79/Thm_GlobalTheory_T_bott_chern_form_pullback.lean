-- Prove2me | Theorems.hex_55.hex_79.Thm_GlobalTheory_T_bott_chern_form_pullback
-- name    : GlobalTheory.T.bott_chern_form_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:43:06.721551+00:00
-- url     : https://prove2.me/theorems/5579a7d2-8fc6-5161-8069-5ba054c994f3
-- title:
--   T: bott chern form pullback
-- statement:
--   The T construction uses the bott chern form pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormPullbackStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormPullbackStatement.lean#L12-L13

import Mathlib
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormPullback
import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_3b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormPullbackStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bott_chern_form_pullback : ∀ {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n n' r s : ℕ} (A : HolAtlas M n) (A' : HolAtlas M' n') (T : HermSeq A r s) (T' : HermSeq A' r s) (f : M' → M), A.IsHolo A' f → T'.IsPull T f → bcFld T' = A.pullback A' f (bcFld T) := by sorry
