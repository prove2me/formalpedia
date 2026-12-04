-- Prove2me | Theorems.hex_7c.hex_0f.Thm_GlobalTheory_LFun_ExSatGL_heckeVec_Tj_zero
-- name    : GlobalTheory.LFun.ExSatGL.heckeVec_Tj_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:56:06.468809+00:00
-- url     : https://prove2.me/theorems/7c0f7646-f4c2-51b8-b748-8aae0b18fc68
-- title:
--   Ex Sat GL: hecke Vec Tj zero
-- statement:
--   The Ex Sat GL construction uses the hecke Vec Tj zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeParameterOfSpherical.lean#L140-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeParameterOfSpherical.lean#L140-L177

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.ExSatGL
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun Polynomial
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.LFun.ExSatGL.heckeVec_Tj_zero (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (ϖ : w.adicCompletion E)
    {x : V} (hx : x ∈ fixed ρ (KGL w n)) : heckeVec ρ (KGL w n) (Tj ℂ n (Ov E w) ϖ 0) x = x := by sorry
