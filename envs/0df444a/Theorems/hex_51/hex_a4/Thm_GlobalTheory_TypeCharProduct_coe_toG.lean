-- Prove2me | Theorems.hex_51.hex_a4.Thm_GlobalTheory_TypeCharProduct_coe_toG
-- name    : GlobalTheory.TypeCharProduct.coe_toG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:18:00.727095+00:00
-- url     : https://prove2.me/theorems/51a4c598-7c1b-5d75-9709-4353f301d9ae
-- title:
--   Type Char Product: coe to G
-- statement:
--   The Type Char Product construction uses the coe to G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L134-L137

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
import Theorems.hex_cb.hex_00.Thm_GlobalTheory_GLm_Cell_coe_toG
import Theorems.hex_b2.hex_02.Thm_GlobalTheory_GLm_HcAssoc_coe_toG
import Theorems.hex_91.hex_5a.Thm_GlobalTheory_GLm_Recip_coe_toG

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

theorem GlobalTheory.TypeCharProduct.coe_toG {n : ℕ} {M : Mt p n} (h : IsUnit M) : ((toG M : Gn p n) : Mt p n) = M := by sorry
