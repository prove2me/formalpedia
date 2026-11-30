-- Prove2me | Theorems.hex_56.hex_c1.Thm_GlobalTheory_EtC_FreeActSum_expo_spec
-- name    : GlobalTheory.EtC.FreeActSum.expo_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:02.818967+00:00
-- url     : https://prove2.me/theorems/56c1af9b-0196-5ef8-90d5-b9860edb7545
-- title:
--   Free Act Sum: expo spec
-- statement:
--   The Free Act Sum construction uses the expo spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootFreeActionFinsuppSum.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootFreeActionFinsuppSum.lean#L44-L46

import Mathlib
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_a5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootFreeActionFinsuppSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FreeActSum

theorem GlobalTheory.EtC.FreeActSum.expo_spec {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (u : Aˣ) :
    rootUnit ζ ^ expo ζ u = ((QuotientGroup.mk u : Aˣ ⧸ H ζ).out)⁻¹ * u := by sorry
