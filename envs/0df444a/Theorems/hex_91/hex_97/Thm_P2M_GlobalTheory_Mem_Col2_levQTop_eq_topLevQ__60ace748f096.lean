-- Prove2me | Theorems.hex_91.hex_97.Thm_P2M_GlobalTheory_Mem_Col2_levQTop_eq_topLevQ__60ace748f096
-- name    : P2M_GlobalTheory_Mem_Col2_levQTop_eq_topLevQ__60ace748f096
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:01.841499+00:00
-- url     : https://prove2.me/theorems/919782a4-2744-5194-af8b-cd3853624e03
-- title:
--   P2 M Global Theory Mem Col2 lev QTop eq top Lev Q  60ace748f096: P2 M Global Theory Mem Col2 lev QTop eq top Lev Q  60ace748f096
-- statement:
--   The P2 M Global Theory Mem Col2 lev QTop eq top Lev Q  60ace748f096 construction uses the P2 M Global Theory Mem Col2 lev QTop eq top Lev Q  60ace748f096 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CongruenceLevelEqDepthSucc.lean#L312-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CongruenceLevelEqDepthSucc.lean#L312-L314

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
variable (R)

theorem P2M_GlobalTheory_Mem_Col2_levQTop_eq_topLevQ__60ace748f096 {c c' : ℕ} (e : c + 1 = c') (hc : 0 < c') : levQTop R sel mu c = topLevQ R sel mu hc := by sorry

alias «GlobalTheory».«Mem».«Col2».«levQTop_eq_topLevQ'» := P2M_GlobalTheory_Mem_Col2_levQTop_eq_topLevQ__60ace748f096
