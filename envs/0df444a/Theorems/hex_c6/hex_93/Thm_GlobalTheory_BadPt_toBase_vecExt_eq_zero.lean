-- Prove2me | Theorems.hex_c6.hex_93.Thm_GlobalTheory_BadPt_toBase_vecExt_eq_zero
-- name    : GlobalTheory.BadPt.toBase_vecExt_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:32:06.883723+00:00
-- url     : https://prove2.me/theorems/c6937f1c-2cba-57a4-8be0-9f7cb166d7db
-- title:
--   Bad Pt: to Base vec Ext eq zero
-- statement:
--   The Bad Pt construction uses the to Base vec Ext eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L46-L55

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibre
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
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H L : PDivGroup p O}

theorem GlobalTheory.BadPt.toBase_vecExt_eq_zero [IsDomain O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (hO : (p : O) = 0) (hK : (p : K) = 0) (x : G.VecExt) (hx : (G.toBase K).vecExt x = 0) : x = 0 := by sorry
