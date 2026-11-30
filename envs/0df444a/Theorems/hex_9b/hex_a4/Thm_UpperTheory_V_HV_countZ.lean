-- Prove2me | Theorems.hex_9b.hex_a4.Thm_UpperTheory_V_HV_countZ
-- name    : UpperTheory.V.HV.countZ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:27:00.411739+00:00
-- url     : https://prove2.me/theorems/9ba46db6-2f05-5c5c-a80b-59e08fdb5ae2
-- title:
--   HV: count Z
-- statement:
--   The HV construction uses the count Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CountZ.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CountZ.lean#L5-L32

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_de.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.countZ :
    PropZ → CountZ := by sorry
