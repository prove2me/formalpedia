-- Prove2me | Theorems.hex_50.hex_28.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_setE_ent
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.setE_ent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:03:51.031911+00:00
-- url     : https://prove2.me/theorems/50283966-9dcf-518c-8ac9-aec124d97933
-- title:
--   J: set E ent
-- statement:
--   The J construction uses the set E ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/OneEntryMem.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/OneEntryMem.lean#L39-L44

import Definitions.hex_7b.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ZeroInjectionMemFourthPower
import Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_OneEntryMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
variable {n : Type} [Fintype n] [DecidableEq n] {N N' : ℕ}
omit [Fintype n] [DecidableEq n]

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.setE_ent (z : n → Fin N' → Fin N → ℂ) (k : Fin N' × Fin N) : setE z k (ent k z) = z := by sorry
