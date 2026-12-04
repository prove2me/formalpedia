-- Prove2me | Theorems.hex_b0.hex_ca.Thm_Formalism_L2_Col_reduction_entry_lower_block
-- name    : Formalism.L2.Col.reduction_entry_lower_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:16:31.023543+00:00
-- url     : https://prove2.me/theorems/b0cacbdb-83ea-5b63-aa40-141f49aea974
-- title:
--   Col: reduction entry lower block
-- statement:
--   The Col construction uses the reduction entry lower block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L150-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L150-L166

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

theorem Formalism.L2.Col.reduction_entry_lower_block {r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} {g : (Fin n → k) ≃ₗ[k] (Fin n → k)}
    (hr : Loc.R1cond k n c r) (hg : ∀ x, r (Loc.inX k n c x) = Loc.inX k n c (g x)) (z : Fin (n + c) → k) (v : Fin c) :
    r z (Fin.natAdd n v) = z (Fin.natAdd n v) +
      ∑ i : Fin c, if v.1 < i.1 then z (Fin.natAdd n i) * r (Loc.eN k (n + c) (n + i.1)) (Fin.natAdd n v) else 0 := by sorry
