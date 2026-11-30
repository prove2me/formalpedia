-- Prove2me | Theorems.hex_63.hex_d2.Thm_MassDataIdxK_isOpen_forall_mulVec
-- name    : MassDataIdxK.isOpen_forall_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:32.17608+00:00
-- url     : https://prove2.me/theorems/63d2dedf-66e1-5102-b948-bd975ec5998e
-- title:
--   Mass Data Idx K: is Open forall mul Vec
-- statement:
--   The Mass Data Idx K construction uses the is Open forall mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/IsOpenForallMulVec.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/IsOpenForallMulVec.lean#L14-L21

import Mathlib
import Definitions.hex_5f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatOpenCompact
import Definitions.hex_9a.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_IsOpenForallMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxK
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

theorem MassDataIdxK.isOpen_forall_mulVec {Λ U : Set (Fin n → Fv F v ⊗[F] E)} (hΛ : IsCompact Λ) (hU : IsOpen U) :
    IsOpen {A : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) | ∀ y ∈ Λ, A *ᵥ y ∈ U} := by sorry
