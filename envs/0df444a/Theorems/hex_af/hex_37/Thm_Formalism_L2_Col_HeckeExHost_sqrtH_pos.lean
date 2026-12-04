-- Prove2me | Theorems.hex_af.hex_37.Thm_Formalism_L2_Col_HeckeExHost_sqrtH_pos
-- name    : Formalism.L2.Col.HeckeExHost.sqrtH_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:55:46.688615+00:00
-- url     : https://prove2.me/theorems/af3735ee-9759-55c4-922a-73e6f9257555
-- title:
--   Hecke Ex Host: sqrt H pos
-- statement:
--   The Hecke Ex Host construction uses the sqrt H pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L286-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L286-L321

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
  (hE : H.EQ ≤ LL)

theorem Formalism.L2.Col.HeckeExHost.sqrtH_pos (i : (hostFields H.toHostRaw ι LL hE).Tau) :
    ∃ r : ℝ, 0 < r ∧ (hostFields H.toHostRaw ι LL hE).embC (sig0 ι LL) i (sqrtH H ι LL hE) = Complex.I * r := by sorry
