-- Prove2me | Theorems.hex_cb.hex_02.Thm_GlobalTheory_PDA_isLev_sqDP
-- name    : GlobalTheory.PDA.isLev_sqDP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:10:13.193428+00:00
-- url     : https://prove2.me/theorems/cb02d768-e4c8-5b39-96f4-28a145b24a6c
-- title:
--   PDA: is Lev sq DP
-- statement:
--   The PDA construction uses the is Lev sq DP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L131-L145

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg

theorem GlobalTheory.PDA.isLev_sqDP (h : J ^ 2 = 0) : IsLev (GlobalTheory.Cris.divided₂ h) 2 := by sorry
