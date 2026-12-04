-- Prove2me | Theorems.hex_85.hex_42.Thm_Formalism_IndefR_CxPass_In3_pGood_of_rho
-- name    : Formalism.IndefR.CxPass.In3.pGood_of_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:50:09.43213+00:00
-- url     : https://prove2.me/theorems/85426799-e009-56c5-8cd7-68d6aab5724d
-- title:
--   In3: p Good of rho
-- statement:
--   The In3 construction uses the p Good of rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PGoodOfRho.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PGoodOfRho.lean#L86-L92

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_4f.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassGood
import Definitions.hex_89.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_PGoodOfRho
import Theorems.hex_67.hex_1e.Thm_Formalism_IndefR_CxPass_In_pGood_of_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)

theorem Formalism.IndefR.CxPass.In3.pGood_of_rho (hρ : I.PRho) {S : Type} [Fintype S] {Ws : S → Type} [∀ s, AddCommGroup (Ws s)]
    [∀ s, Module K (Ws s)] (τ : ∀ s, Representation K G (Ws s)) : I.PGood τ := by sorry
