-- Prove2me | Theorems.hex_b3.hex_d3.Thm_GlobalTheory_Plug_TwistLevels_ram_finite
-- name    : GlobalTheory.Plug.TwistLevels.ram_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:21.734669+00:00
-- url     : https://prove2.me/theorems/b3d3b74c-8f10-5e9b-817d-21a38efa4811
-- title:
--   Twist Levels: ram finite
-- statement:
--   The Twist Levels construction uses the ram finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CardKPNeZero.lean#L46-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CardKPNeZero.lean#L46-L74

import Mathlib
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CardKPNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Plug GlobalTheory.Plug.TwistLevels
open Formalism.L2.Host

theorem GlobalTheory.Plug.TwistLevels.ram_finite (B : Base) (f : Fr B.toPre) (T : TwDat B) (χ : HChar B.host.E) (hχ : χ ∈ T.set f) :
    {Q : HeightOneSpectrum (𝓞 B.host.E) | ¬ χ.UnrAt Q}.Finite := by sorry
