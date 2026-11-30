-- Prove2me | Theorems.hex_ba.hex_38.Thm_GlobalTheory_EtC_FreeActSum_tau_mul
-- name    : GlobalTheory.EtC.FreeActSum.tau_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:01.748264+00:00
-- url     : https://prove2.me/theorems/ba38bf42-b053-586d-8683-1f49b52099fc
-- title:
--   Free Act Sum: tau mul
-- statement:
--   The Free Act Sum construction uses the tau mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootFreeActionFinsuppSum.lean#L51-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootFreeActionFinsuppSum.lean#L51-L70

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

theorem GlobalTheory.EtC.FreeActSum.tau_mul {q : ℕ} [NeZero q] {A : Type} [CommRing A] [Nontrivial A] (ζ : Prim q A) (u : Aˣ) (n : ℕ) :
    tau ζ (rootUnit ζ ^ n * u) = tau ζ u + n := by sorry
