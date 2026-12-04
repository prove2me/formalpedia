-- Prove2me | Theorems.hex_9e.hex_67.Thm_GlobalTheory_KerRangeCount_finrank_comap_mkQ
-- name    : GlobalTheory.KerRangeCount.finrank_comap_mkQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:52.034792+00:00
-- url     : https://prove2.me/theorems/9e673aef-676c-55ca-8b28-c334d18976e6
-- title:
--   Ker Range Count: finrank comap mk Q
-- statement:
--   The Ker Range Count construction uses the finrank comap mk Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L192-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L192-L201

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
variable {k V : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem GlobalTheory.KerRangeCount.finrank_comap_mkQ (A : Submodule k V) (W : Submodule k (V ⧸ A)) :
    Module.finrank k (W.comap A.mkQ) = Module.finrank k A + Module.finrank k W := by sorry
