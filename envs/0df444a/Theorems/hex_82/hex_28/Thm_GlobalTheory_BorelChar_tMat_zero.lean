-- Prove2me | Theorems.hex_82.hex_28.Thm_GlobalTheory_BorelChar_tMat_zero
-- name    : GlobalTheory.BorelChar.tMat_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:07:00.650137+00:00
-- url     : https://prove2.me/theorems/8228e21a-0561-5ad7-9eb6-830bf4085333
-- title:
--   Borel Char: t Mat zero
-- statement:
--   The Borel Char construction uses the t Mat zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BorelMultiplicativeEqProdDiagonalValuations.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BorelMultiplicativeEqProdDiagonalValuations.lean#L77-L81

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
import Definitions.hex_2c.hex_ff.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawaB
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_3a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelMultiplicativeEqProdDiagonalValuations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BorelChar
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
local notation "⟪" b "⟫" => (((b : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)

theorem GlobalTheory.BorelChar.tMat_zero (ϖ : L) (m : ℕ) : tMat ϖ n m 0 = 1 := by sorry
