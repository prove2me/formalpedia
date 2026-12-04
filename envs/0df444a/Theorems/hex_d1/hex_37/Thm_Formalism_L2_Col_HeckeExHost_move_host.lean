-- Prove2me | Theorems.hex_d1.hex_37.Thm_Formalism_L2_Col_HeckeExHost_move_host
-- name    : Formalism.L2.Col.HeckeExHost.move_host
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:55:03.706405+00:00
-- url     : https://prove2.me/theorems/d137b201-3dbe-540f-a826-abb3caf7f5fc
-- title:
--   Hecke Ex Host: move host
-- statement:
--   The Hecke Ex Host construction uses the move host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L351-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L351-L391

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

theorem Formalism.L2.Col.HeckeExHost.move_host (P : HeightOneSpectrum (𝓞 (hostFields H.toHostRaw ι LL hE).E)) (hP : sqrtHO H ι LL hE ∈ P.asIdeal) :
    P.asIdeal.comap (hostFields H.toHostRaw ι LL hE).conjO ≠ P.asIdeal := by sorry
