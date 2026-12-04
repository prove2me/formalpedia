-- Prove2me | Theorems.hex_67.hex_bb.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_apply_eq_sum
-- name    : GlobalTheory.Mem.Col2.JetEx.VacEqPf.apply_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:27:23.278951+00:00
-- url     : https://prove2.me/theorems/67bbd473-b7cc-5ad8-bd86-0d51f9420a2b
-- title:
--   Vac Eq Pf: apply eq sum
-- statement:
--   The Vac Eq Pf construction uses the apply eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L146-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L146-L154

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

theorem GlobalTheory.Mem.Col2.JetEx.VacEqPf.apply_eq_sum {n : ℕ} (γ : Sp X.E n ≃ₗ[X.E] Sp X.E n) (x : Sp X.E n) (i : Fin n) :
    γ x i = ∑ j, γ (Pi.single j 1) i * x j := by sorry
