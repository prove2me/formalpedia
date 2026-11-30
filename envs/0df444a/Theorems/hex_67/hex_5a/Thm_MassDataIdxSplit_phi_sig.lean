-- Prove2me | Theorems.hex_67.hex_5a.Thm_MassDataIdxSplit_phi_sig
-- name    : MassDataIdxSplit.phi_sig
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:59.410697+00:00
-- url     : https://prove2.me/theorems/675a03ad-ef73-55eb-a65d-677577bc87cc
-- title:
--   Mass Data Idx Split: phi sig
-- statement:
--   The Mass Data Idx Split construction uses the phi sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PhiBijective.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PhiBijective.lean#L40-L49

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

theorem MassDataIdxSplit.phi_sig (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (ι : E →ₐ[F] K) (t : K ⊗[F] E) :
    phi σ ι (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR K σ t) = (phi σ ι t).swap := by sorry
