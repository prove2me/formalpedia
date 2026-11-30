-- Prove2me | Theorems.hex_b5.hex_d9.Thm_MassDataMassesW_KCptW_zsmul_mem_latHat
-- name    : MassDataMassesW.KCptW.zsmul_mem_latHat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:47:44.393168+00:00
-- url     : https://prove2.me/theorems/b5d95404-8036-5470-83f7-2bc4798509e8
-- title:
--   KCpt W: zsmul mem lat Hat
-- statement:
--   The KCpt W construction uses the zsmul mem lat Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L61-L65

import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem MassDataMassesW.KCptW.zsmul_mem_latHat (L0 L : Set (Fin n → E)) (N : ℤ) (h : ∀ μ ∈ L0, N • μ ∈ L)
    {x : Fin n → Af F ⊗[F] E} (hx : x ∈ latHat (F := F) L0) : N • x ∈ latHat (F := F) L := by sorry
