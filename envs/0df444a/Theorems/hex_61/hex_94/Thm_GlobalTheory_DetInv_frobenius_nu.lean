-- Prove2me | Theorems.hex_61.hex_94.Thm_GlobalTheory_DetInv_frobenius_nu
-- name    : GlobalTheory.DetInv.frobenius_nu
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:34:13.193709+00:00
-- url     : https://prove2.me/theorems/6194738e-dbd8-5629-819c-58378c9ec275
-- title:
--   Det Inv: frobenius nu
-- statement:
--   The Det Inv construction uses the frobenius nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/XiMuAssociatedOfPrimitiveRoots.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/XiMuAssociatedOfPrimitiveRoots.lean#L11-L16

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistedDivisibility
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_1e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltIsDomainValuationRing
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XiMuAssociatedOfPrimitiveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.frobenius_nu {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) :
    WittVector.frobenius (nu ε) = mu ε := by sorry
