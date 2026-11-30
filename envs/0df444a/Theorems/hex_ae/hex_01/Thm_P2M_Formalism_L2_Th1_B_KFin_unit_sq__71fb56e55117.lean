-- Prove2me | Theorems.hex_ae.hex_01.Thm_P2M_Formalism_L2_Th1_B_KFin_unit_sq__71fb56e55117
-- name    : P2M_Formalism_L2_Th1_B_KFin_unit_sq__71fb56e55117
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:56.578497+00:00
-- url     : https://prove2.me/theorems/ae01ae32-7435-5ae2-8571-05fa6d594675
-- title:
--   P2 M Formalism L2 Th1 B KFin unit sq  71fb56e55117: P2 M Formalism L2 Th1 B KFin unit sq  71fb56e55117
-- statement:
--   The P2 M Formalism L2 Th1 B KFin unit sq  71fb56e55117 construction uses the P2 M Formalism L2 Th1 B KFin unit sq  71fb56e55117 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LatticePointInKernelSubgroup.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LatticePointInKernelSubgroup.lean#L72-L79

import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LatticePointInKernelSubgroup
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KFin
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit GaussOne)

theorem P2M_Formalism_L2_Th1_B_KFin_unit_sq__71fb56e55117 (b : ℤ_[2]) (hb : ‖b‖ = 1) : ‖1 - (((b : ℚ_[2]) : ℂ_[2])) ^ 2‖ ≤ 4⁻¹ := by sorry

alias «Formalism».«L2».«Th1».«B».«KFin».«unit_sq'» := P2M_Formalism_L2_Th1_B_KFin_unit_sq__71fb56e55117
