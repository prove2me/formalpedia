-- Prove2me | Theorems.hex_d8.hex_07.Thm_UpperTheory_orbitalFiber_support_finite
-- name    : UpperTheory.orbitalFiber_support_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:21:59.861136+00:00
-- url     : https://prove2.me/theorems/d8070825-31d5-5cbf-8ecd-43938ada9fb8
-- title:
--   Upper Theory: orbital Fiber support finite
-- statement:
--   The Upper Theory construction uses the orbital Fiber support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/OrbitalFiberSupportFinite.lean#L3-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/OrbitalFiberSupportFinite.lean#L3-L28

import Definitions.hex_f9.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_FibAbs
import Definitions.hex_bf.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitalFiberSupportFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.orbitalFiber_support_finite :
    UpperTheory.V.Z.Sym.Glob.Fib.SuppFin := by sorry
