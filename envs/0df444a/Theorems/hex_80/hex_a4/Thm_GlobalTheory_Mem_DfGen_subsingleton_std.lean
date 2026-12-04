-- Prove2me | Theorems.hex_80.hex_a4.Thm_GlobalTheory_Mem_DfGen_subsingleton_std
-- name    : GlobalTheory.Mem.DfGen.subsingleton_std
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:45:38.061984+00:00
-- url     : https://prove2.me/theorems/80a46c4c-5814-5bed-ba4b-ff4743cac8ba
-- title:
--   Df Gen: subsingleton std
-- statement:
--   The Df Gen construction uses the subsingleton std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowsPrescribedUnitaryFormsStandIns.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowsPrescribedUnitaryFormsStandIns.lean#L56-L58

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_56.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandIns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DfGen
attribute [local instance] GlobalTheory.Mem.Col2.starE

theorem GlobalTheory.Mem.DfGen.subsingleton_std {k : ℕ} (h : k = 0) : Subsingleton (EuclideanSpace ℂ (Fin k)) := by sorry
