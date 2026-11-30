-- Prove2me | Theorems.hex_59.hex_0b.Thm_UpperTheory_V_Fr_Box_map_map
-- name    : UpperTheory.V.Fr.Box.map_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:00.91881+00:00
-- url     : https://prove2.me/theorems/590bff46-1dde-5dc1-b055-735d17ef93c4
-- title:
--   Box: map map
-- statement:
--   The Box construction uses the map map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PresDefs.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PresDefs.lean#L51-L52

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Theorems.hex_30.hex_e8.Thm_UpperTheory_V_Fr_NRep_map_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
variable {F : Frame l k} {n : ℕ}
open UpperTheory.V.Fr.Box
variable {C C' : Type} [CommRing C] [CommRing C']

theorem UpperTheory.V.Fr.Box.map_map {C'' : Type} [CommRing C''] (f : C →+* C') (f' : C' →+* C'') (B : Box F n C) :
    (B.map f).map f' = B.map (f'.comp f) := by sorry
