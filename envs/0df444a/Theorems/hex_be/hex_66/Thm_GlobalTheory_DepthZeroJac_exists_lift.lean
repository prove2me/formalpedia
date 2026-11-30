-- Prove2me | Theorems.hex_be.hex_66.Thm_GlobalTheory_DepthZeroJac_exists_lift
-- name    : GlobalTheory.DepthZeroJac.exists_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:10.517107+00:00
-- url     : https://prove2.me/theorems/be66672a-c820-4649-a71e-7f5a480ec6ec
-- title:
--   Depth Zero Jac: exists lift
-- statement:
--   The Depth Zero Jac construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L294-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L294-L329

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ}

theorem GlobalTheory.DepthZeroJac.exists_lift {Z : Fin n → Fin n → Prop} (hZ : ∀ i l j, Z i l → Z l j → False)
    (u : GL (Fin n) 𝓀[k]) (hu : ∀ i j, ¬ Z i j → (u.val - 1) i j = 0) :
    ∃ a : GL (Fin n) 𝒪[k], red k n a = u ∧ (∀ i j, ¬ Z i j → ((incl k n a).val - 1) i j = 0) ∧
      ∀ i j, ¬ Z i j → ((incl k n a⁻¹).val - 1) i j = 0 := by sorry
