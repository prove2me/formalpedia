-- Prove2me | Theorems.hex_b6.hex_16.Thm_GlobalTheory_Formalism_L2_Col_HostOk_b_ne
-- name    : GlobalTheory.Formalism.L2.Col.HostOk.b_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:41.95595+00:00
-- url     : https://prove2.me/theorems/b616981a-be44-5df9-a284-f92e50dc2523
-- title:
--   Host Ok: b ne
-- statement:
--   The Host Ok construction uses the b ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivOfMem.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivOfMem.lean#L47-L56

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivOfMem
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.FrobeniusOrbits
open _root_.Formalism.L2.DIV
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open GlobalTheory.Formalism.L2.Col.HostOk
variable {R : Ranks} {H : _root_.Formalism.BasicNotions.Host R} (T : Frame H)

theorem GlobalTheory.Formalism.L2.Col.HostOk.b_ne (H : _root_.Formalism.BasicNotions.Host R) : H.sqrtMinusD ≠ -H.sqrtMinusD := by sorry
