-- Prove2me | Theorems.hex_81.hex_d2.Thm_P2M_UpperTheory_RealTr_aux__7b72c34e1c41
-- name    : P2M_UpperTheory_RealTr_aux__7b72c34e1c41
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:28:19.148427+00:00
-- url     : https://prove2.me/theorems/81d2e4ec-cd91-5fe0-9a11-c916dacdb8f5
-- title:
--   P2 M Upper Theory Real Tr aux  7b72c34e1c41: P2 M Upper Theory Real Tr aux  7b72c34e1c41
-- statement:
--   The P2 M Upper Theory Real Tr aux  7b72c34e1c41 construction uses the P2 M Upper Theory Real Tr aux  7b72c34e1c41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/Conclusion2.lean#L17-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/Conclusion2.lean#L17-L59

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
import Definitions.hex_37.hex_04.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RhoStrict
import Definitions.hex_e0.hex_54.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DivSupp
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
import Definitions.hex_d2.hex_54.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_Conclusion2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)

theorem P2M_UpperTheory_RealTr_aux__7b72c34e1c41 :
    ∀ (n : ℕ) (ν : Wt n), Dom ν → cf (chR n * alt (domC (ν - rhoV n) + rhoV n)) (ν + rhoV n) = 1 := by sorry

alias «UpperTheory».«RealTr».«aux₃» := P2M_UpperTheory_RealTr_aux__7b72c34e1c41
