-- Prove2me | Theorems.hex_72.hex_d3.Thm_GlobalTheory_LocalDepthCompare_exists_overLa_of_not_charZero
-- name    : GlobalTheory.LocalDepthCompare.exists_overLa_of_not_charZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:19:05.109788+00:00
-- url     : https://prove2.me/theorems/72d311fd-2288-57a6-b277-cefb61aa8123
-- title:
--   Local Depth Compare: exists over La of not char Zero
-- statement:
--   The Local Depth Compare construction uses the exists over La of not char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsOverLaOfNotCharZero.lean#L71-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsOverLaOfNotCharZero.lean#L71-L129

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOverLaOfNotCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS)
open Formalism.L2.Pj
open GlobalTheory GlobalTheory.LocalDepthCompare
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LocalDepthCompare.exists_overLa_of_not_charZero (io : K →+* K') (hT : ¬ CharZero (ResidueField V)) :
    ∃ (la : HeightOneSpectrum (𝓞 K)) (e : ℕ), OverLa la V io e := by sorry
