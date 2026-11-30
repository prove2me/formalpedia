-- Prove2me | Theorems.hex_4a.hex_ee.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_map_tor
-- name    : UpperTheory.V.UnitaryThreeInertia.TorStep.map_tor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:12:07.514908+00:00
-- url     : https://prove2.me/theorems/4aeede94-8977-5390-8526-5bb7aa892ae4
-- title:
--   Tor Step: map tor
-- statement:
--   The Tor Step construction uses the map tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L97-L105

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]

theorem UpperTheory.V.UnitaryThreeInertia.TorStep.map_tor {S : Type} [CommRing S] (f : R →+* S) (t : Rˣ) :
    GeneralLinearGroup.map f (tor R t) = tor S (Units.map f.toMonoidHom t) := by sorry
