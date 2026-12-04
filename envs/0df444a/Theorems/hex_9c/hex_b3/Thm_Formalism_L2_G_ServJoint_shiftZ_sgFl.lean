-- Prove2me | Theorems.hex_9c.hex_b3.Thm_Formalism_L2_G_ServJoint_shiftZ_sgFl
-- name    : Formalism.L2.G.ServJoint.shiftZ_sgFl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:00:54.466621+00:00
-- url     : https://prove2.me/theorems/9cb3e500-4be6-5c0a-b8b2-49322f27e0e7
-- title:
--   Serv Joint: shift Z sg Fl
-- statement:
--   The Serv Joint construction uses the shift Z sg Fl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/ShiftIdealSgFl.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/ShiftIdealSgFl.lean#L25-L30

import Definitions.hex_d6.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_8d.hex_76.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LocalizationStructureHolds
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Indef Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {D : D7}

theorem Formalism.L2.G.ServJoint.shiftZ_sgFl (L : SizeData₂ D) (u : D.what₂.Word) (z : HeightOneSpectrum (𝓞 D.what₂.LL)) :
    shiftZ (sgFl L u) z = ⌊ur D (D.plEq.symm z) (L.sg u (D.plEq.symm z))⌋ := by sorry
