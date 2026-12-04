-- Prove2me | Theorems.hex_9a.hex_50.Thm_UpperTheory_V_GC_gLink_quot
-- name    : UpperTheory.V.GC.gLink_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:04:55.477766+00:00
-- url     : https://prove2.me/theorems/9a50191b-5cde-5d16-880e-61731eddda1c
-- title:
--   GC: g Link quot
-- statement:
--   The GC construction uses the g Link quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/GLinkQuot.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/GLinkQuot.lean#L75-L80

import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory UpperTheory.V UpperTheory.V.GC
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] (l : ℕ) [Fact l.Prime]
variable {F Ω}

theorem UpperTheory.V.GC.gLink_quot (hl : l ≠ 2) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : ContainsAbove S l) {K : Subgroup (G F Ω)}
    (h1 : K.Normal) (h2 : IsOpen (K : Set (G F Ω))) (h3 : ¬ l ∣ K.index)
    [(tameN (S : Set (HeightOneSpectrum (𝓞 F))) K).Normal] :
    GLink l S K (QuotientGroup.mk' (tameN (S : Set (HeightOneSpectrum (𝓞 F))) K)) := by sorry
