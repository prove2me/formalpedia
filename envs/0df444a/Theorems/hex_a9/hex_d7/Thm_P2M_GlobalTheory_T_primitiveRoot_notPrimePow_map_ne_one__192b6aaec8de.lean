-- Prove2me | Theorems.hex_a9.hex_d7.Thm_P2M_GlobalTheory_T_primitiveRoot_notPrimePow_map_ne_one__192b6aaec8de
-- name    : P2M_GlobalTheory_T_primitiveRoot_notPrimePow_map_ne_one__192b6aaec8de
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:26:20.133059+00:00
-- url     : https://prove2.me/theorems/a9d70ff1-dbea-4333-9e48-d3762f6a1394
-- title:
--   P2 M Global Theory T primitive Root not Prime Pow map ne one  192b6aaec8de: P2 M Global Theory T primitive Root not Prime Pow map ne one  192b6aaec8de
-- statement:
--   The P2 M Global Theory T primitive Root not Prime Pow map ne one  192b6aaec8de construction uses the P2 M Global Theory T primitive Root not Prime Pow map ne one  192b6aaec8de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimitiveRootNotPrimePowMapNeOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimitiveRootNotPrimePowMapNeOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOne
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_4c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_primitiveRoot_notPrimePow_map_ne_one__192b6aaec8de : ∀ (k : Type) [Field k] (O : Type) [CommRing O] [IsDomain O] (f : O →+* k) (ζ : O) (n : ℕ), 1 < n → IsPrimitiveRoot ζ n → (¬ IsPrimePow n) → f ζ ≠ 1 := by sorry

alias «GlobalTheory».«T».«primitiveRoot_notPrimePow_map_ne_one'» := P2M_GlobalTheory_T_primitiveRoot_notPrimePow_map_ne_one__192b6aaec8de
