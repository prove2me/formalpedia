-- Prove2me | Theorems.hex_73.hex_bb.Thm_PositivityTheory_tft_PlacesPf_liesOver_of_cont
-- name    : PositivityTheory.tft.PlacesPf.liesOver_of_cont
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:35:57.163102+00:00
-- url     : https://prove2.me/theorems/73bb3381-6574-5149-9a7f-cef7fd16a6f4
-- title:
--   Places Pf: lies Over of cont
-- statement:
--   The Places Pf construction uses the lies Over of cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L69-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L69-L97

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Module GroundTheory.Global GroundTheory.Global.SemiLocal Topology
open PositivityTheory PositivityTheory.tft PositivityTheory.tft.PlacesPf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.tft.PlacesPf.liesOver_of_cont (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (i : v.adicCompletion F →+* w.adicCompletion E) (hi : Continuous i)
    (hc : ∀ x : F, i (algebraMap F _ x) = algebraMap E _ (algebraMap F E x)) :
    w.asIdeal.LiesOver v.asIdeal := by sorry
