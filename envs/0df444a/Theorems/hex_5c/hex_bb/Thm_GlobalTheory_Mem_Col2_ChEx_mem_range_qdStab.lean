-- Prove2me | Theorems.hex_5c.hex_bb.Thm_GlobalTheory_Mem_Col2_ChEx_mem_range_qdStab
-- name    : GlobalTheory.Mem.Col2.ChEx.mem_range_qdStab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:52:26.974309+00:00
-- url     : https://prove2.me/theorems/5cbb47be-b854-59a2-a611-832aa7fa9ace
-- title:
--   Ch Ex: mem range qd Stab
-- statement:
--   The Ch Ex construction uses the mem range qd Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugatedChartDataLocalLevelAtQ.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugatedChartDataLocalLevelAtQ.lean#L35-L46

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelConjBaseLatticeUnitaryStatement
import Definitions.hex_c1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugatedChartDataLocalLevelAtQ
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChEx

theorem GlobalTheory.Mem.Col2.ChEx.mem_range_qdStab {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
    (H : Subgroup (GLG E n SG)) (p : DecoF E n ST SG Q) (γ : URat hc n) :
    γ ∈ (qdStab (hc := hc) (Θ := Θ) H p).range ↔ ∃ g : UF E n × H × Θ.grp, ufGL E n g.1 = γ.1 ∧ g • p = p := by sorry
