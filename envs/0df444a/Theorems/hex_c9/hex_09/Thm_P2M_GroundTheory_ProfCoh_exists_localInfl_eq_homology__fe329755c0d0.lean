-- Prove2me | Theorems.hex_c9.hex_09.Thm_P2M_GroundTheory_ProfCoh_exists_localInfl_eq_homology__fe329755c0d0
-- name    : P2M_GroundTheory_ProfCoh_exists_localInfl_eq_homology__fe329755c0d0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:04.613538+00:00
-- url     : https://prove2.me/theorems/c90933b1-e42d-5f12-a80b-cf416f2b2aac
-- title:
--   P2 M Ground Theory Prof Coh exists local Infl eq homology  fe329755c0d0: P2 M Ground Theory Prof Coh exists local Infl eq homology  fe329755c0d0
-- statement:
--   The P2 M Ground Theory Prof Coh exists local Infl eq homology  fe329755c0d0 construction uses the P2 M Ground Theory Prof Coh exists local Infl eq homology  fe329755c0d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L189-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L189-L207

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

theorem P2M_GroundTheory_ProfCoh_exists_localInfl_eq_homology__fe329755c0d0 (n : ℕ)
    (z : (cochainsComplex (galUnitsZ (v.adicCompletion K.1)
      (AlgebraicClosure (v.adicCompletion K.1)))).cycles n)
    (y₀ : (cochainsComplex (localLevelRep ι F)).X n)
    (hy₀ : ((localCochainsInfl ι F).f n).hom y₀ = ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
      (AlgebraicClosure (v.adicCompletion K.1)))).iCycles n).hom z) :
    ∃ y : cohomology (localLevelRep ι F) n, (localInfl ι F n).hom y =
      ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
        (AlgebraicClosure (v.adicCompletion K.1)))).homologyπ n).hom z := by sorry

alias «GroundTheory».«ProfCoh».«exists_localInfl_eq_homologyπ» := P2M_GroundTheory_ProfCoh_exists_localInfl_eq_homology__fe329755c0d0
