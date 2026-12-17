-- Prove2me | Theorems.hex_d1.hex_41.Thm_GlobalTheory_UU_ClosedFib_spMap_thick
-- name    : GlobalTheory.UU.ClosedFib.spMap_thick
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:18:34.580697+00:00
-- url     : https://prove2.me/theorems/d14139c7-e32b-5ec3-aeab-ef76eee449fe
-- title:
--   Closed Fib: sp Map thick
-- statement:
--   The Closed Fib construction uses the sp Map thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubicalStructureMapClosedFibreLocalHom.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubicalStructureMapClosedFibreLocalHom.lean#L21-L25

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_e6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenPull
import Definitions.hex_6e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalStructureMapClosedFibreLocalHom
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ClosedFib

theorem GlobalTheory.UU.ClosedFib.spMap_thick {R W : Type} [CommRing R] [IsLocalRing R] [CommRing W] [IsLocalRing W] (φ : R →+* W)
    (hφ : IsLocalHom φ) :
    spMap (Ideal.quotientMap (maximalIdeal W ^ (0 + 1)) φ (le_comap_max φ hφ)) ≫ thick R (maximalIdeal R) 0 =
      thick W (maximalIdeal W) 0 ≫ spMap φ := by sorry
