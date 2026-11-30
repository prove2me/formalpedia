-- Prove2me | Theorems.hex_cb.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_locW_smul
-- name    : Formalism.MainNotions.OrbitPlaces.locW_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:26.287411+00:00
-- url     : https://prove2.me/theorems/cb76a9dd-2e12-5e40-a449-08ced14e5063
-- title:
--   Orbit Places: loc W smul
-- statement:
--   The Orbit Places construction uses the loc W smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L706-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L706-L708

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {w : D.what₂.places.Pl} {V : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
  {Λ : Submodule (𝓞 D.what₂.LL) V}

theorem Formalism.MainNotions.OrbitPlaces.locW_smul {z : V} (hz : z ∈ locW D.what₂.places w Λ) {c : D.what₂.LL} (hc : c ∈ intW D.what₂.places w) :
    c • z ∈ locW D.what₂.places w Λ := by sorry
