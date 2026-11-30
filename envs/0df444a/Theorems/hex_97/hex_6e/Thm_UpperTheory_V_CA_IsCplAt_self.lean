-- Prove2me | Theorems.hex_97.hex_6e.Thm_UpperTheory_V_CA_IsCplAt_self
-- name    : UpperTheory.V.CA.IsCplAt.self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:08.025726+00:00
-- url     : https://prove2.me/theorems/976ef414-435e-5736-b0b5-93d3163d7d2b
-- title:
--   Is Cpl At: self
-- statement:
--   The Is Cpl At construction uses the self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/IsLocalHom.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/IsLocalHom.lean#L50-L55

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.CA

theorem UpperTheory.V.CA.IsCplAt.self (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] : IsCplAt (maximalIdeal R) R := by sorry
