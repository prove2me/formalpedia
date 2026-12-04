-- Prove2me | Theorems.hex_9f.hex_a6.Thm_Formalism_L2_Ker_kerStdExOn_of
-- name    : Formalism.L2.Ker.kerStdExOn_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:14:42.862109+00:00
-- url     : https://prove2.me/theorems/9fa6cc6f-12e1-55d0-8f54-964f6aabbede
-- title:
--   Ker: ker Std Ex On of
-- statement:
--   The Ker construction uses the ker Std Ex On of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms.lean#L71-L78

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_cc.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_EmbCInjective
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_fe.hex_54.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IntCurveOfScale
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
import Definitions.hex_58.hex_41.Def_Formalism_LocalToGlobal_AlgebraicTheory_LocNormScale
import Definitions.hex_7d.hex_80.Def_Formalism_LocalToGlobal_AlgebraicTheory_SplitPlaceScaledBound
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Definitions.hex_44.hex_2d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.AlgTh (KerStd)

theorem Formalism.L2.Ker.kerStdExOn_of (Q : D7 → ℕ → Prop) (hK : ∀ D, KappaOn Q D) : KerStdExOn Q := by sorry
