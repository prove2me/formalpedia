-- Prove2me | Theorems.hex_9c.hex_04.Thm_PositivityTheory_DzMono_val_lt_one_iff_alt
-- name    : PositivityTheory.DzMono.val_lt_one_iff_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:18.121699+00:00
-- url     : https://prove2.me/theorems/9c04b807-1b97-54d1-8468-125ab0aa96f6
-- title:
--   Dz Mono: val lt one iff alt
-- statement:
--   The Dz Mono construction uses the val lt one iff alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DepthZeroMonomial/ValLtOneIff.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DepthZeroMonomial/ValLtOneIff.lean#L18-L22

import Mathlib
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_33.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_LeviInductionForms
import Definitions.hex_8c.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DepthZeroMonomial_ValLtOneIff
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.DzMono
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}

theorem PositivityTheory.DzMono.val_lt_one_iff_alt (x : w.adicCompletion E) :
    ValuativeRel.valuation (w.adicCompletion E) x < 1 ↔ Valued.v x < 1 := by sorry
