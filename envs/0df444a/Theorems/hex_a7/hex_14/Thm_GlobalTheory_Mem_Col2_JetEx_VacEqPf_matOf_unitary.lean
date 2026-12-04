-- Prove2me | Theorems.hex_a7.hex_14.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_matOf_unitary
-- name    : GlobalTheory.Mem.Col2.JetEx.VacEqPf.matOf_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:33:50.295+00:00
-- url     : https://prove2.me/theorems/a714f878-43bb-50e0-880b-f802edb4a99a
-- title:
--   Vac Eq Pf: mat Of unitary
-- statement:
--   The Vac Eq Pf construction uses the mat Of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L181-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L181-L196

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetEx GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)

theorem GlobalTheory.Mem.Col2.JetEx.VacEqPf.matOf_unitary (hok : s.Ok) {n : ℕ} (γ : UF X.E n) :
    letI := D.host.cmStar
    matOf s γ.1 ∈ Matrix.unitaryGroup (Fin n) D.host.E := by sorry
