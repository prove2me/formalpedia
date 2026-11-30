-- Prove2me | Theorems.hex_59.hex_99.Thm_GlobalTheory_ExportFromInputs_index_extend
-- name    : GlobalTheory.ExportFromInputs.index_extend
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:02.577266+00:00
-- url     : https://prove2.me/theorems/5999de8a-34e1-5661-860c-284f4feef832
-- title:
--   Export From Inputs: index extend
-- statement:
--   The Export From Inputs construction uses the index extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L130-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L130-L151

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs

theorem GlobalTheory.ExportFromInputs.index_extend {O R S W : Type} [CommRing O] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra O R] [Algebra R S] [Algebra O S]
    [IsScalarTower O R S] [AddCommGroup W] [Module O W] (hinj : Function.Injective (algebraMap R S))
    [Module.Finite R S] (l : ℕ) {V T : Submodule O W} {L : Submodule R (R ⊗[O] W)} {e : ℝ}
    (hT : IsLatIn (T.baseChange R) (V.baseChange R)) (hL : IsLatIn L (V.baseChange R))
    (h : sIdx l (T.baseChange R) L ≤ e) (M : Submodule S (S ⊗[O] W)) (hM : IsLatIn M (V.baseChange S)) :
    sIdx l M (Submodule.span S
      ((LinearMap.rTensor W (IsScalarTower.toAlgHom O R S).toLinearMap) '' (L : Set (R ⊗[O] W)))) ≤
      sIdx l M (T.baseChange S) + e := by sorry
