-- Prove2me | Theorems.hex_7b.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_VolumeCarry_sig_apply
-- name    : Formalism.L2.GlobalTheoryTheory.VolumeCarry.sig_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:25.906178+00:00
-- url     : https://prove2.me/theorems/7bc561d4-c455-5203-b3d7-ce437e9ca064
-- title:
--   Volume Carry: sig apply
-- statement:
--   The Volume Carry construction uses the sig apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/VolumeCarry/VolumeTheoremTwoOfC3Stable.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/VolumeCarry/VolumeTheoremTwoOfC3Stable.lean#L19-L19

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_7a.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_SiegelWeilFiniteVolumeCase
import Definitions.hex_90.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassRatioBoundPower
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_ac.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_VolumeCarry_VolumeTheoremTwoOfC3Stable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.VolumeCarry
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.VolumeCarry.sig_apply (D : D7) (a : D.host.E) : (D.sp.cm.sig : D.host.E →+* D.host.E) a = star a := by sorry
