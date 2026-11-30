-- Prove2me | Theorems.hex_be.hex_99.Thm_GlobalTheory_LKTorus_idF_map_algebraMap
-- name    : GlobalTheory.LKTorus.idF_map_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:57.913484+00:00
-- url     : https://prove2.me/theorems/be999250-1e89-51c2-86bb-da4a52032e29
-- title:
--   LKTorus: id F map algebra Map
-- statement:
--   The LKTorus construction uses the id F map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L46-L53

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]

theorem GlobalTheory.LKTorus.idF_map_algebraMap (r : ℚˣ) :
    idF ℚ L (Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom r) =
      ratId ℚ L (Units.map (algebraMap ℚ L).toMonoidHom r) := by sorry
