-- Prove2me | Theorems.hex_49.hex_5f.Thm_Formalism_L2_Col_cq_bd_sum
-- name    : Formalism.L2.Col.cq_bd_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:39.597427+00:00
-- url     : https://prove2.me/theorems/495f599a-bdad-59fd-ab76-2f4e6b63c39e
-- title:
--   Col: cq bd sum
-- statement:
--   The Col construction uses the cq bd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L227-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L227-L230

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
open Classical
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.cq_bd_sum {ι : Type} (s : Finset ι) {m : ℕ} (f : ι → E) (h : ∀ i ∈ s, IntAt P ((q : E) ^ m * f i)) :
    IntAt P ((q : E) ^ m * ∑ i ∈ s, f i) := by sorry
