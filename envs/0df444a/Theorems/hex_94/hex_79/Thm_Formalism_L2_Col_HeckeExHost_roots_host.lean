-- Prove2me | Theorems.hex_94.hex_79.Thm_Formalism_L2_Col_HeckeExHost_roots_host
-- name    : Formalism.L2.Col.HeckeExHost.roots_host
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:50.920862+00:00
-- url     : https://prove2.me/theorems/94796656-bf7c-5e06-a0c6-652b2caf5f07
-- title:
--   Hecke Ex Host: roots host
-- statement:
--   The Hecke Ex Host construction uses the roots host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L336-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L336-L349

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

theorem Formalism.L2.Col.HeckeExHost.roots_host (hmu : H.toHostRaw.MuPM) (z : (hostFields H.toHostRaw ι LL hE).E) (hz : ∃ n : ℕ, 0 < n ∧ z ^ n = 1) :
    z = 1 ∨ z = -1 := by sorry
