-- Prove2me | Theorems.hex_4b.hex_42.Thm_GlobalTheory_BlockPoint_SwapPolar_mid_lin
-- name    : GlobalTheory.BlockPoint.SwapPolar.mid_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:13:41.418515+00:00
-- url     : https://prove2.me/theorems/4b423fd6-a51e-520d-abb1-75145233a5d3
-- title:
--   Swap Polar: mid lin
-- statement:
--   The Swap Polar construction uses the mid lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialIdentity.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialIdentity.lean#L26-L40

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_22.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentity
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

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
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SwapPolar
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.BlockPoint.SwapPolar.mid_lin {x y : κ} (hxy : x ≠ y) (c r : κ → ℝ) (hrx : r x = 0) (hry : r y = 0)
    (hr : ∀ z, z ≠ x → z ≠ y → r z = c z) :
    mid x y (lin c) = C ((c x + c y) / 2) * (X x + X y) + lin r := by sorry
