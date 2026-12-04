-- Prove2me | Theorems.hex_d2.hex_9d.Thm_P2M_GroundTheory_ProfCoh_exists_infLocalInfl_eq_homology__1235eb76fb39
-- name    : P2M_GroundTheory_ProfCoh_exists_infLocalInfl_eq_homology__1235eb76fb39
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:58.627072+00:00
-- url     : https://prove2.me/theorems/d29d3cbf-0518-5e2e-8f9a-19b0bbe20771
-- title:
--   P2 M Ground Theory Prof Coh exists inf Local Infl eq homology  1235eb76fb39: P2 M Ground Theory Prof Coh exists inf Local Infl eq homology  1235eb76fb39
-- statement:
--   The P2 M Ground Theory Prof Coh exists inf Local Infl eq homology  1235eb76fb39 construction uses the P2 M Ground Theory Prof Coh exists inf Local Infl eq homology  1235eb76fb39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L158-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L158-L172

import Mathlib
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_4e.hex_d1.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfColimit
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
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
set_option maxHeartbeats 4000000

theorem P2M_GroundTheory_ProfCoh_exists_infLocalInfl_eq_homology__1235eb76fb39 (n : ℕ)
    (z : (cochainsComplex (galUnitsZ v.Completion (AlgebraicClosure v.Completion))).cycles n)
    (y₀ : (cochainsComplex (infLocalLevelRep ι F)).X n)
    (hy₀ : ((infLocalCochainsInfl ι F).f n).hom y₀ = ((cochainsComplex (galUnitsZ v.Completion (AlgebraicClosure v.Completion))).iCycles n).hom z) :
    ∃ y : cohomology (infLocalLevelRep ι F) n, (infLocalInfl ι F n).hom y =
      ((cochainsComplex (galUnitsZ v.Completion (AlgebraicClosure v.Completion))).homologyπ n).hom z := by sorry

alias «GroundTheory».«ProfCoh».«exists_infLocalInfl_eq_homologyπ» := P2M_GroundTheory_ProfCoh_exists_infLocalInfl_eq_homology__1235eb76fb39
