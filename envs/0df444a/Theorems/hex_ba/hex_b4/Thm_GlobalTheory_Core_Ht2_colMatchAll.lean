-- Prove2me | Theorems.hex_ba.hex_b4.Thm_GlobalTheory_Core_Ht2_colMatchAll
-- name    : GlobalTheory.Core.Ht2.colMatchAll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:29.844486+00:00
-- url     : https://prove2.me/theorems/bab47822-188a-5b9a-9dbb-76837c0df32c
-- title:
--   Ht2: col Match All
-- statement:
--   The Ht2 construction uses the col Match All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ColMatchAll.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ColMatchAll.lean#L12-L25

import Mathlib
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColMatchAll
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyLaws
import Definitions.hex_5e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColMatchAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Ht2

theorem GlobalTheory.Core.Ht2.colMatchAll : ColMatchAll := by sorry
