-- Prove2me | Theorems.hex_c2.hex_99.Thm_GlobalTheory_CxForm_HolAtlas_loc_add
-- name    : GlobalTheory.CxForm.HolAtlas.loc_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:02:17.328328+00:00
-- url     : https://prove2.me/theorems/c29984a4-b82f-5f7c-b3ad-031c084e252d
-- title:
--   Hol Atlas: loc add
-- statement:
--   The Hol Atlas construction uses the loc add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormOneAddMulSmul.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormOneAddMulSmul.lean#L15-L18

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsComplexFormMulStatement
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.CxForm.HolAtlas.loc_add (α β : A.Fld) (i : A.ι) (v : V n) : A.loc (α + β) i v = A.loc α i v + A.loc β i v := by sorry
