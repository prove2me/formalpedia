-- Prove2me | Theorems.hex_67.hex_13.Thm_GlobalTheory_Mem_Col2_valC_finiteDimensional
-- name    : GlobalTheory.Mem.Col2.valC_finiteDimensional
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:56:25.799236+00:00
-- url     : https://prove2.me/theorems/671341c4-ca93-547a-9963-cf0fda166422
-- title:
--   Col2: val C finite Dimensional
-- statement:
--   The Col2 construction uses the val C finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ComplexFormsFiniteDimensional.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ComplexFormsFiniteDimensional.lean#L8-L23

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_0c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexFormsFiniteDimensional
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2

theorem GlobalTheory.Mem.Col2.valC_finiteDimensional {E K ι : Type} [Field E] [Field K] [CharZero K] [Fintype ι] {n : ℕ}
    (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n) :
    FiniteDimensional ℂ (ValC (Gr emb σ n) lam) := by sorry
