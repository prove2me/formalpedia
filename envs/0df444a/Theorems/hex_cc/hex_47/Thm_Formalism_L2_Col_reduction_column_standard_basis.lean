-- Prove2me | Theorems.hex_cc.hex_47.Thm_Formalism_L2_Col_reduction_column_standard_basis
-- name    : Formalism.L2.Col.reduction_column_standard_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:16:26.312392+00:00
-- url     : https://prove2.me/theorems/cc4729ea-89b3-5bef-b9b9-b07b3f6b6e16
-- title:
--   Col: reduction column standard basis
-- statement:
--   The Col construction uses the reduction column standard basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L113-L118

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k] {n c : ℕ}

theorem Formalism.L2.Col.reduction_column_standard_basis {r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hr : Loc.R1cond k n c r) {i : ℕ} (l : Fin (n + c))
    (hl : n + i ≤ l.1) : r (Loc.eN k (n + c) (n + i)) l = if l.1 = n + i then 1 else 0 := by sorry
