-- Prove2me | Theorems.hex_a9.hex_78.Thm_GlobalTheory_Mem_DiagSp_pY_eq_N_add
-- name    : GlobalTheory.Mem.DiagSp.pY_eq_N_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:36:31.753482+00:00
-- url     : https://prove2.me/theorems/a97805c9-b8cf-55a3-8b87-7274ca71b03b
-- title:
--   Diag Sp: p Y eq N add
-- statement:
--   The Diag Sp construction uses the p Y eq N add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpacesNormHasFrame.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpacesNormHasFrame.lean#L77-L80

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_07.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpacesNormHasFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DiagSp
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped TensorProduct
variable (R : Ranks)

theorem GlobalTheory.Mem.DiagSp.pY_eq_N_add (j : ℕ) (hj : j < R.m) : pY R j = R.N j + (R.m - 1 - j) / 2 := by sorry
