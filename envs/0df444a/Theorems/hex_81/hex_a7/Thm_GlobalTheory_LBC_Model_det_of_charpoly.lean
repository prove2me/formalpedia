-- Prove2me | Theorems.hex_81.hex_a7.Thm_GlobalTheory_LBC_Model_det_of_charpoly
-- name    : GlobalTheory.LBC.Model.det_of_charpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:45:01.7024+00:00
-- url     : https://prove2.me/theorems/81a7c4f3-f932-5b9e-9ad1-8f05bb75594c
-- title:
--   Model: det of charpoly
-- statement:
--   The Model construction uses the det of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L67-L76

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC GlobalTheory.LBC.Model
variable {k k' : Type} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']

theorem GlobalTheory.LBC.Model.det_of_charpoly {s : k' ≃ₐ[k] k'} (hs : ∀ t, t ∈ Subgroup.zpowers s) {n : ℕ} {g : GL (Fin n) k'}
    {γ : GL (Fin n) k} (h : (γ : Matrix (Fin n) (Fin n) k).charpoly.map (algebraMap k k') =
      (norm k s g : Matrix (Fin n) (Fin n) k').charpoly) :
    GeneralLinearGroup.det γ = Units.map (Algebra.norm k : k' →* k) (GeneralLinearGroup.det g) := by sorry
