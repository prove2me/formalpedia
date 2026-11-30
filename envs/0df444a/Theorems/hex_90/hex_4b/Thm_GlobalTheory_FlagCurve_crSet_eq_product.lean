-- Prove2me | Theorems.hex_90.hex_4b.Thm_GlobalTheory_FlagCurve_crSet_eq_product
-- name    : GlobalTheory.FlagCurve.crSet_eq_product
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:07:47.843137+00:00
-- url     : https://prove2.me/theorems/904b70b5-c974-56a2-9aa0-730eedb73c70
-- title:
--   Flag Curve: cr Set eq product
-- statement:
--   The Flag Curve construction uses the cr Set eq product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardCrossingSetEqGrassmannianDim.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardCrossingSetEqGrassmannianDim.lean#L32-L39

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_38.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurve

theorem GlobalTheory.FlagCurve.crSet_eq_product (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) :
    crSet ι N j = Finset.univ ×ˢ ((Finset.univ.filter fun a : Fin N => (a : ℕ) < j) ×ˢ
      (Finset.univ.filter fun b : Fin N => j ≤ (b : ℕ))) := by sorry
