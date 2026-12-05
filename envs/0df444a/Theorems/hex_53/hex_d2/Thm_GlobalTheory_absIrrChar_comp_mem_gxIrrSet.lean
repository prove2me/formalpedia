-- Prove2me | Theorems.hex_53.hex_d2.Thm_GlobalTheory_absIrrChar_comp_mem_gxIrrSet
-- name    : GlobalTheory.absIrrChar_comp_mem_gxIrrSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:51.83872+00:00
-- url     : https://prove2.me/theorems/53d279fc-ec22-55cc-b65f-750a682da94e
-- title:
--   Global Theory: abs Irr Char comp mem gx Irr Set
-- statement:
--   The Global Theory construction uses the abs Irr Char comp mem gx Irr Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharCompMemComplexIrrCharSet.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharCompMemComplexIrrCharSet.lean#L11-L36

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
import Definitions.hex_54.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharCompMemComplexIrrCharSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
noncomputable section
open GlobalTheory

theorem GlobalTheory.absIrrChar_comp_mem_gxIrrSet : ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G] {K : Type} [inst_2 : Field K]
    [inst_3 : CharZero K] (σ : K →+* ℂ) (χ : G → K), IsAbsIrrChar χ →
    (fun g => σ (χ g)) ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ := by sorry
