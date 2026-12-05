-- Prove2me | Theorems.hex_85.hex_b1.Thm_GlobalTheory_BCT_LocAE_mem_GLint_of_entries_inv
-- name    : GlobalTheory.BCT.LocAE.mem_GLint_of_entries_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:58:04.212502+00:00
-- url     : https://prove2.me/theorems/85b11354-ad97-513b-90af-b25ffdfac6d8
-- title:
--   Loc AE: mem GLint of entries inv
-- statement:
--   The Loc AE construction uses the mem GLint of entries inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteAdelicUnitaryComponentMemIntegra.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteAdelicUnitaryComponentMemIntegra.lean#L8-L16

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteAdelicUnitaryComponentMemIntegra
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.LocAE

theorem GlobalTheory.BCT.LocAE.mem_GLint_of_entries_inv {L : Type} [Field L] {k : ℕ} (O : Subring L) (g : GL (Fin k) L)
    (h1 : ∀ i j, g.1 i j ∈ O) (h2 : ∀ i j, g⁻¹.1 i j ∈ O) : g ∈ Formalism.UG.GLint (Fin k) O := by sorry
