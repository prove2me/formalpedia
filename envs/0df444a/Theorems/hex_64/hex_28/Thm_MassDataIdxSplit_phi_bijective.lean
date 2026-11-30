-- Prove2me | Theorems.hex_64.hex_28.Thm_MassDataIdxSplit_phi_bijective
-- name    : MassDataIdxSplit.phi_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:49.532768+00:00
-- url     : https://prove2.me/theorems/64280b80-2415-4ab1-bd0b-68b5412bcbef
-- title:
--   Mass Data Idx Split: phi bijective
-- statement:
--   The Mass Data Idx Split construction uses the phi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PhiBijective.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PhiBijective.lean#L19-L38

import Mathlib
import Definitions.hex_7a.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfParts
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSplit
open scoped TensorProduct
variable {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]

theorem MassDataIdxSplit.phi_bijective (σ : E →ₐ[F] E) (ι : E →ₐ[F] K) (h2 : Module.finrank F E = 2) (a : E) (ha : σ a ≠ a) :
    Function.Bijective (phi σ ι) := by sorry
