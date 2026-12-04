-- Prove2me | Theorems.hex_c2.hex_f9.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Bf_col
-- name    : Formalism.L2.SG.Pf.SlabNDensePf.Bf_col
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:26:49.518901+00:00
-- url     : https://prove2.me/theorems/c2f94c18-73d6-5ff8-8746-4f5455fdcae7
-- title:
--   Slab NDense Pf: Bf col
-- statement:
--   The Slab NDense Pf construction uses the Bf col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L25-L27

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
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
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
attribute [local instance] starRA
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.Pf.SlabNDensePf.Bf_col (k : Kap X) : Bf X *ᵥ Pi.single k 1 = incl X.B.I (bv X k) := by sorry
