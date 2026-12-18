-- Prove2me | Theorems.hex_63.hex_ae.Thm_GlobalTheory_T_cartierDual_primePow_conv_pairing
-- name    : GlobalTheory.T.cartierDual_primePow_conv_pairing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:10:32.30918+00:00
-- url     : https://prove2.me/theorems/63aeb6bf-0de1-5c1e-9e96-0c82195e33ba
-- title:
--   T: cartier Dual prime Pow conv pairing
-- statement:
--   The T construction uses the cartier Dual prime Pow conv pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualPrimePowConvPairingStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualPrimePowConvPairingStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualPrimePowConvPairing
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_df.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualPrimePowConvPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cartierDual_primePow_conv_pairing : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n r : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n), (χ ^ p ^ r) (a ^ p ^ r) = χ (mulBy R (G.A n) (p ^ r) a) ^ p ^ r := by sorry
