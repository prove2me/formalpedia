-- Prove2me | Theorems.hex_a7.hex_7c.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_conj
-- name    : Formalism.L2.SG.Pf.SlabNDensePf.cg_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:47:24.30615+00:00
-- url     : https://prove2.me/theorems/a77c77b2-a595-51b3-af90-e3e92107de08
-- title:
--   Slab NDense Pf: cg conj
-- statement:
--   The Slab NDense Pf construction uses the cg conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SkewHermitianApproximation.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SkewHermitianApproximation.lean#L61-L63

import Mathlib
import Definitions.hex_e8.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseCong
import Definitions.hex_9b.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SkewHermitianApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.SlabNDensePf.cg_conj (y : X.B.I.Gf) : Bf X * Mf X y * Bf' X = X.B.I.fmat y := by sorry
