-- Prove2me | Theorems.hex_65.hex_fb.Thm_GlobalTheory_Mem_Col2_mem_levDiag
-- name    : GlobalTheory.Mem.Col2.mem_levDiag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:49:20.462481+00:00
-- url     : https://prove2.me/theorems/65fb21b5-da2a-5575-9ff1-2e35d5412f2d
-- title:
--   Col2: mem lev Diag
-- statement:
--   The Col2 construction uses the mem lev Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CongruenceLevelEqDepthSucc.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CongruenceLevelEqDepthSucc.lean#L31-L31

import Mathlib
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {κ K : Type} [CommRing κ] [Field K] {N n : ℕ}
variable (h : n ≤ N) (l : Lev κ K n)

theorem GlobalTheory.Mem.Col2.mem_levDiag (a : GL (Fin N) κ) : a ∈ (levDiag h l).H ↔ ∃ g ∈ l.H, diagEmb κ h g = a := by sorry
