-- Prove2me | Theorems.hex_69.hex_3d.Thm_PositivityTheory_tft_PlacesPf_absNorm_eq
-- name    : PositivityTheory.tft.PlacesPf.absNorm_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:33:15.704759+00:00
-- url     : https://prove2.me/theorems/693dfb76-3e18-55a7-9469-7bb9818aca6c
-- title:
--   Places Pf: abs Norm eq
-- statement:
--   The Places Pf construction uses the abs Norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/NonsplitUniqueness/Places.lean#L59-L67

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
import Theorems.hex_bf.hex_9b.Thm_GlobalTheory_AnisoSize_absNorm_eq
import Theorems.hex_d7.hex_10.Thm_GlobalTheory_LFun_InertChart_absNorm_eq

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

theorem PositivityTheory.tft.PlacesPf.absNorm_eq (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 F)).asIdeal ^ UpperTheory.ConvolutionTheory.resDeg F w := by sorry
