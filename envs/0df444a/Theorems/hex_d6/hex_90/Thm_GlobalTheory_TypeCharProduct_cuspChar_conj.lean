-- Prove2me | Theorems.hex_d6.hex_90.Thm_GlobalTheory_TypeCharProduct_cuspChar_conj
-- name    : GlobalTheory.TypeCharProduct.cuspChar_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:41:03.968144+00:00
-- url     : https://prove2.me/theorems/d6903aaf-c597-508d-9606-34732b6f6593
-- title:
--   Type Char Product: cusp Char conj
-- statement:
--   The Type Char Product construction uses the cusp Char conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L328-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L328-L340

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.TypeCharProduct
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TypeCharProduct.cuspChar_conj {ι : Type} [Fintype ι] [DecidableEq ι] (θ : Tor p (Fintype.card ι) →* ℂˣ)
    (u v h : Matrix ι ι (ZMod p)) (hvu : v * u = 1) : cuspChar θ (u * h * v) = cuspChar θ h := by sorry
