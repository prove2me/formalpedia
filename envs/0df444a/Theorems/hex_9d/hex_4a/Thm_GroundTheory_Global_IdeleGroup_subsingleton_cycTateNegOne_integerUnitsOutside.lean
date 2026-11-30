-- Prove2me | Theorems.hex_9d.hex_4a.Thm_GroundTheory_Global_IdeleGroup_subsingleton_cycTateNegOne_integerUnitsOutside
-- name    : GroundTheory.Global.IdeleGroup.subsingleton_cycTateNegOne_integerUnitsOutside
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:22.835922+00:00
-- url     : https://prove2.me/theorems/9d4ae515-701f-5c55-bd95-2b794a81ccdc
-- title:
--   Idele Group: subsingleton cyc Tate Neg One integer Units Outside
-- statement:
--   The Idele Group construction uses the subsingleton cyc Tate Neg One integer Units Outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand.lean#L43-L53

import Mathlib
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_98.hex_d6.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh
open scoped NumberField.LiesOver
open SemiLocal (PlacesOver)
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L] [Fintype Gal(L/K)]

theorem GroundTheory.Global.IdeleGroup.subsingleton_cycTateNegOne_integerUnitsOutside (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, ∀ w : PlacesOver L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (σ : Gal(L/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    Subsingleton (CycTateNegOne (Representation.ofMulDistribMulAction Gal(L/K)
      ((v : ↥Sᶜ) → (w : PlacesOver L v.1) → (w.1.adicCompletionIntegers L)ˣ)) σ) := by sorry
