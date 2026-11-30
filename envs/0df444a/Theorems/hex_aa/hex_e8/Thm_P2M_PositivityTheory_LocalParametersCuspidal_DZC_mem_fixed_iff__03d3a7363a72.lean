-- Prove2me | Theorems.hex_aa.hex_e8.Thm_P2M_PositivityTheory_LocalParametersCuspidal_DZC_mem_fixed_iff__03d3a7363a72
-- name    : P2M_PositivityTheory_LocalParametersCuspidal_DZC_mem_fixed_iff__03d3a7363a72
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:43:17.943164+00:00
-- url     : https://prove2.me/theorems/aae840d5-fe61-416d-a0b5-1055faa0a250
-- title:
--   P2 M Positivity Theory Local Parameters Cuspidal DZC mem fixed iff  03d3a7363a72: P2 M Positivity Theory Local Parameters Cuspidal DZC mem fixed iff  03d3a7363a72
-- statement:
--   The P2 M Positivity Theory Local Parameters Cuspidal DZC mem fixed iff  03d3a7363a72 construction uses the P2 M Positivity Theory Local Parameters Cuspidal DZC mem fixed iff  03d3a7363a72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/FixedOfCharNeBotIff.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/FixedOfCharNeBotIff.lean#L18-L21

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_FixedOfCharNeBotIff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DZC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem P2M_PositivityTheory_LocalParametersCuspidal_DZC_mem_fixed_iff__03d3a7363a72 {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {K : Subgroup G} {v : V} : v ∈ fixed ρ K ↔ ∀ u ∈ K, ρ u v = v := by sorry

alias «PositivityTheory».«LocalParametersCuspidal».«DZC».«mem_fixed_iff'» := P2M_PositivityTheory_LocalParametersCuspidal_DZC_mem_fixed_iff__03d3a7363a72
