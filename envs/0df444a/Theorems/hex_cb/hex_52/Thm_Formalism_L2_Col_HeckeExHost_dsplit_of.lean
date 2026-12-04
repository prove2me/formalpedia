-- Prove2me | Theorems.hex_cb.hex_52.Thm_Formalism_L2_Col_HeckeExHost_dsplit_of
-- name    : Formalism.L2.Col.HeckeExHost.dsplit_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:54.269837+00:00
-- url     : https://prove2.me/theorems/cb520cc0-1de2-5701-b1f3-aa0d33072e74
-- title:
--   Hecke Ex Host: dsplit of
-- statement:
--   The Hecke Ex Host construction uses the dsplit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L223-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L223-L237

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
variable {X : Fields}

theorem Formalism.L2.Col.HeckeExHost.dsplit_of (hX : X.Ok) {s0 : X.E} (y0 : 𝓞 X.E) (hy0 : (y0 : X.E) = s0)
    (hmove : ∀ P : HeightOneSpectrum (𝓞 X.E), y0 ∈ P.asIdeal → P.asIdeal.comap X.conjO ≠ P.asIdeal) :
    ∀ s : X.Eˣ, (s : X.E) = s0 → ∀ P : HeightOneSpectrum (𝓞 X.E), ordF P s ≠ 0 →
      (aboveF (L := X.E) X.F (P.under (𝓞 X.F))).card ≠ 1 := by sorry
