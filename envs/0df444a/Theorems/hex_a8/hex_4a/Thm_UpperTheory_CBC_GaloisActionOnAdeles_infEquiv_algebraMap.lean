-- Prove2me | Theorems.hex_a8.hex_4a.Thm_UpperTheory_CBC_GaloisActionOnAdeles_infEquiv_algebraMap
-- name    : UpperTheory.CBC.GaloisActionOnAdeles.infEquiv_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:14:51.378886+00:00
-- url     : https://prove2.me/theorems/a84a750b-0b40-57e8-a162-2af214cd9481
-- title:
--   Galois Action On Adeles: inf Equiv algebra Map
-- statement:
--   The Galois Action On Adeles construction uses the inf Equiv algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L101-L108

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_cd.hex_74.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSGalAdEx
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
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory UpperTheory.CBC UpperTheory.CBC.GaloisActionOnAdeles
variable {M : Type} [Field M]

theorem UpperTheory.CBC.GaloisActionOnAdeles.infEquiv_algebraMap (σ : M ≃+* M) (x : M) :
    infEquiv σ (algebraMap M (InfiniteAdeleRing M) x) = algebraMap M (InfiniteAdeleRing M) (σ x) := by sorry
