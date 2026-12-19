-- Prove2me | Theorems.hex_bc.hex_15.Thm_PositivityTheory_tft_PlacesPf_unique_of_not_split
-- name    : PositivityTheory.tft.PlacesPf.unique_of_not_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:44:02.815394+00:00
-- url     : https://prove2.me/theorems/bc15d0f1-66aa-5341-805d-610b818df185
-- title:
--   Places Pf: unique of not split
-- statement:
--   The Places Pf construction uses the unique of not split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L47-L57

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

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

theorem PositivityTheory.tft.PlacesPf.unique_of_not_split [IsGalois F E] (hp : (finrank F E).Prime) (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ UpperTheory.ConvolutionTheory.GM.Split E v) (w w' : PlacesOver E v) : w' = w := by sorry
