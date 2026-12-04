-- Prove2me | Theorems.hex_d5.hex_56.Thm_GlobalTheory_FormsDescent_repr_coordMap
-- name    : GlobalTheory.FormsDescent.repr_coordMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:25:32.025937+00:00
-- url     : https://prove2.me/theorems/d5568a14-cdd2-529e-9044-db6413a7629c
-- title:
--   Forms Descent: repr coord Map
-- statement:
--   The Forms Descent construction uses the repr coord Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasRatBasisOfAct.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasRatBasisOfAct.lean#L18-L21

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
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
noncomputable section
open GlobalTheory GlobalTheory.FormsDescent
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

theorem GlobalTheory.FormsDescent.repr_coordMap (F : Subfield K) (b : Module.Basis ι K V) (φ : K →ₗ[F] K) (v : V) (i : ι) :
    b.repr (coordMap F b φ v) i = φ (b.repr v i) := by sorry
