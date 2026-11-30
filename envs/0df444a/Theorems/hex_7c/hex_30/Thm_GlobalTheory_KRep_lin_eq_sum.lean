-- Prove2me | Theorems.hex_7c.hex_30.Thm_GlobalTheory_KRep_lin_eq_sum
-- name    : GlobalTheory.KRep.lin_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:48:06.359696+00:00
-- url     : https://prove2.me/theorems/7c3054d7-5a0d-5c1d-86ce-734e97946cab
-- title:
--   KRep: lin eq sum
-- statement:
--   The KRep construction uses the lin eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionLeftExactFunctorKernelSquareMatrix.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionLeftExactFunctorKernelSquareMatrix.lean#L50-L57

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorsOfCardHomResidueFieldLeStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleGeneratorsTowerLocalRingStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChainLeIInfSupPowSmulTopOfPrecompleteStatement
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMapsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftExactFunctorRepresentableTorsionModulesStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing CategoryTheory GlobalTheory.SelFun Formalism.MainNotions.BlochKatoReduction
open GlobalTheory GlobalTheory.KRep

theorem GlobalTheory.KRep.lin_eq_sum {Λ : Type} [CommRing Λ] {a : ℕ} {B : Type} [AddCommGroup B] [Module Λ B]
    (u : (Fin a → Λ) →ₗ[Λ] B) (c : Fin a → Λ) : u c = ∑ i, c i • u (Pi.single i 1) := by sorry
