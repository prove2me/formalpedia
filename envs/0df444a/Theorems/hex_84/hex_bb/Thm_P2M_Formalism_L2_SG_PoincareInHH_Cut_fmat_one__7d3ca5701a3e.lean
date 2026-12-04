-- Prove2me | Theorems.hex_84.hex_bb.Thm_P2M_Formalism_L2_SG_PoincareInHH_Cut_fmat_one__7d3ca5701a3e
-- name    : P2M_Formalism_L2_SG_PoincareInHH_Cut_fmat_one__7d3ca5701a3e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:37.767309+00:00
-- url     : https://prove2.me/theorems/84bbf1b7-7734-595a-9d2b-53ca9d067fd5
-- title:
--   P2 M Formalism L2 SG Poincare In HH Cut fmat one  7d3ca5701a3e: P2 M Formalism L2 SG Poincare In HH Cut fmat one  7d3ca5701a3e
-- statement:
--   The P2 M Formalism L2 SG Poincare In HH Cut fmat one  7d3ca5701a3e construction uses the P2 M Formalism L2 SG Poincare In HH Cut fmat one  7d3ca5701a3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHFinOrd.lean#L254-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHFinOrd.lean#L254-L255

import Mathlib
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_PoincareInHH_Cut_fmat_one__7d3ca5701a3e : X.B.I.fmat 1 = 1 := by sorry

alias «Formalism».«L2».«SG».«PoincareInHH».«Cut».«fmat_one'» := P2M_Formalism_L2_SG_PoincareInHH_Cut_fmat_one__7d3ca5701a3e
