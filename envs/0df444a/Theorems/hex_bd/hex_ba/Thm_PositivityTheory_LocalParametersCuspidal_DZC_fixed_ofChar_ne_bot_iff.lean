-- Prove2me | Theorems.hex_bd.hex_ba.Thm_PositivityTheory_LocalParametersCuspidal_DZC_fixed_ofChar_ne_bot_iff
-- name    : PositivityTheory.LocalParametersCuspidal.DZC.fixed_ofChar_ne_bot_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:15:11.152864+00:00
-- url     : https://prove2.me/theorems/bdba8154-decf-535f-886d-2b07ff92ccfd
-- title:
--   DZC: fixed of Char ne bot iff
-- statement:
--   The DZC construction uses the fixed of Char ne bot iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/FixedOfCharNeBotIff.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/FixedOfCharNeBotIff.lean#L36-L50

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

theorem PositivityTheory.LocalParametersCuspidal.DZC.fixed_ofChar_ne_bot_iff {G : Type} [Group G] (ψ : G →* ℂˣ) (K : Subgroup G) :
    fixed (GlobalTheory.SmGL.ofChar ψ) K ≠ ⊥ ↔ ∀ u ∈ K, ψ u = 1 := by sorry
