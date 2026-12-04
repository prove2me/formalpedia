-- Prove2me | Theorems.hex_5b.hex_ef.Thm_PositivityTheory_RgJS_LocalizationEmbedding_padS_inj
-- name    : PositivityTheory.RgJS.LocalizationEmbedding.padS_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:52.762085+00:00
-- url     : https://prove2.me/theorems/5bef5932-bb53-52c6-aa67-93cfdfd77778
-- title:
--   Localization Embedding: pad S inj
-- statement:
--   The Localization Embedding construction uses the pad S inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L79-L80

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding

theorem PositivityTheory.RgJS.LocalizationEmbedding.padS_inj {m k : ℕ} (hk : k ≤ m) : Function.Injective (padS hk) := by sorry
