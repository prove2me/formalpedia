-- Prove2me | Theorems.hex_6d.hex_47.Thm_GroundTheory_ProfCoh_exists_d_eq_of_localInfl_eq_zero
-- name    : GroundTheory.ProfCoh.exists_d_eq_of_localInfl_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:13.059588+00:00
-- url     : https://prove2.me/theorems/6d47a67b-8274-5140-a793-7c15432b70c2
-- title:
--   Prof Coh: exists d eq of local Infl eq zero
-- statement:
--   The Prof Coh construction uses the exists d eq of local Infl eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L211-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L211-L221

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
set_option maxHeartbeats 4000000

theorem GroundTheory.ProfCoh.exists_d_eq_of_localInfl_eq_zero (n : ℕ) (w : (cochainsComplex (localLevelRep ι F)).cycles n)
    (hy : (localInfl ι F n).hom (((cochainsComplex (localLevelRep ι F)).homologyπ n).hom w) = 0) :
    ∃ u : (cochainsComplex (galUnitsZ (v.adicCompletion K.1)
        (AlgebraicClosure (v.adicCompletion K.1)))).X ((ComplexShape.up ℕ).prev n),
      ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
        (AlgebraicClosure (v.adicCompletion K.1)))).d _ n).hom u =
        ((localCochainsInfl ι F).f n).hom (((cochainsComplex (localLevelRep ι F)).iCycles n).hom w) := by sorry
