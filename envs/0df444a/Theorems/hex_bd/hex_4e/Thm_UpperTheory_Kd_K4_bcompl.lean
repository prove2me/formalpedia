-- Prove2me | Theorems.hex_bd.hex_4e.Thm_UpperTheory_Kd_K4_bcompl
-- name    : UpperTheory.Kd.K4.bcompl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:36:47.282207+00:00
-- url     : https://prove2.me/theorems/bd4e34a8-1fe0-5812-8cf3-c7a6c0290321
-- title:
--   K4: bcompl
-- statement:
--   The K4 construction uses the bcompl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/Bcompl.lean#L153-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/Bcompl.lean#L153-L188

import Mathlib
import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_50.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitEvalEqKummerClassStatement
import Definitions.hex_16.hex_80.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Bcompl
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
open UpperTheory.Kd.K4.BoundedComplement

theorem UpperTheory.Kd.K4.bcompl :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w : ℕ), IsAdicComplete (idl l) (X.B N l w) := by sorry
