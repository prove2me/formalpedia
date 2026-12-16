-- Prove2me | Theorems.hex_99.hex_68.Thm_GlobalTheory_Core_Cls_TrueF_selBF
-- name    : GlobalTheory.Core.Cls.TrueF.selBF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:24:04.058065+00:00
-- url     : https://prove2.me/theorems/9968ee99-3774-52be-8ebd-d03fdfd58fb0
-- title:
--   True F: sel BF
-- statement:
--   The True F construction uses the sel BF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsTrueWith.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsTrueWith.lean#L77-L77

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TrueColumnTupleTrivialEqOne
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
import Theorems.hex_f7.hex_fc.Thm_GlobalTheory_Core_Cls_SelBJF_selBF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Cls
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}

theorem GlobalTheory.Core.Cls.TrueF.selBF {eps : ℝ} {Fm : FamP eps} (h : TrueF Fm) : SelBF Fm := by sorry
