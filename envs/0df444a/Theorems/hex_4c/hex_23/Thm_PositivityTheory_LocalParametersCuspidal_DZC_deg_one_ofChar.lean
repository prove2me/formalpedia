-- Prove2me | Theorems.hex_4c.hex_23.Thm_PositivityTheory_LocalParametersCuspidal_DZC_deg_one_ofChar
-- name    : PositivityTheory.LocalParametersCuspidal.DZC.deg_one_ofChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:28:51.315575+00:00
-- url     : https://prove2.me/theorems/4c2362b5-f237-5c56-addf-70f1c0d4d3ff
-- title:
--   DZC: deg one of Char
-- statement:
--   The DZC construction uses the deg one of Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DegOneOfChar.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DegOneOfChar.lean#L18-L20

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_8a.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotIsTemperedGLDetRepTwo_09eadfe22f830d76
import Definitions.hex_e2.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DegOneOfChar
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

theorem PositivityTheory.LocalParametersCuspidal.DZC.deg_one_ofChar (x : IrrGL (w.adicCompletion E)) (hx : x.1 = 1) :
    ∃ (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hχ : IsSmoothChar χ), x = IrrGL.ofChar χ hχ := by sorry
