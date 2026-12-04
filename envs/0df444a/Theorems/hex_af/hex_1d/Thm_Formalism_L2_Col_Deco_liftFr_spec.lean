-- Prove2me | Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_Deco_liftFr_spec
-- name    : Formalism.L2.Col.Deco.liftFr_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:24.891305+00:00
-- url     : https://prove2.me/theorems/af1d9ca9-f347-5f4e-b773-be2c2da4fd9c
-- title:
--   Deco: lift Fr spec
-- statement:
--   The Deco construction uses the lift Fr spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInstY.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInstY.lean#L23-L23

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.Deco.liftFr_spec {d : Deco E n ST SG} {w : SG} (h : d.HasLift w) : d.IsLift w (d.liftFr w) := by sorry
