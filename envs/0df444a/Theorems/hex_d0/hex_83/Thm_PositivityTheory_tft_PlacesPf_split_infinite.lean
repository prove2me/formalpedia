-- Prove2me | Theorems.hex_d0.hex_83.Thm_PositivityTheory_tft_PlacesPf_split_infinite
-- name    : PositivityTheory.tft.PlacesPf.split_infinite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:46:31.537729+00:00
-- url     : https://prove2.me/theorems/d08396ec-4c63-5bab-8624-33fb6c5bc136
-- title:
--   Places Pf: split infinite
-- statement:
--   The Places Pf construction uses the split infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L25-L34

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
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

theorem PositivityTheory.tft.PlacesPf.split_infinite [IsGalois F E] :
    {v : HeightOneSpectrum (𝓞 F) | SplitsCompletely E v}.Infinite := by sorry
