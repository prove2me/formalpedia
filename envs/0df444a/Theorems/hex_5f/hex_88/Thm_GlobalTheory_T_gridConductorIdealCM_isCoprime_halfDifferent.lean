-- Prove2me | Theorems.hex_5f.hex_88.Thm_GlobalTheory_T_gridConductorIdealCM_isCoprime_halfDifferent
-- name    : GlobalTheory.T.gridConductorIdealCM_isCoprime_halfDifferent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:33:33.771362+00:00
-- url     : https://prove2.me/theorems/5f88abb3-1ac4-512c-a1da-69fb57b22d22
-- title:
--   T: grid Conductor Ideal CM is Coprime half Different
-- statement:
--   The T construction uses the grid Conductor Ideal CM is Coprime half Different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridConductorIdealCMIsCoprimeHalfDifferentStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridConductorIdealCMIsCoprimeHalfDifferentStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridConductorIdealCMIsCoprimeHalfDifferent
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_af.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridConductorIdealCMIsCoprimeHalfDifferentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gridConductorIdealCM_isCoprime_halfDifferent : ∀ {D : D7} {T : Type} {L : LevCh D T} (P : Places L), Nat.Coprime D.host.pde (D.host.QS * D.host.q) → Nat.Coprime D.host.pde' (D.host.QS * D.host.q) → IsCoprime (condE P) D.host.𝔟 := by sorry
