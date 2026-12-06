-- Prove2me | Theorems.hex_bc.hex_24.Thm_GlobalTheory_BaseVacuum_thetaVectorUpToUnits_thZero_of_even
-- name    : GlobalTheory.BaseVacuum.thetaVectorUpToUnits_thZero_of_even
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:40:29.45222+00:00
-- url     : https://prove2.me/theorems/bc244a8e-515d-552a-8d59-90a8e402d318
-- title:
--   Base Vacuum: theta Vector Up To Units th Zero of even
-- statement:
--   The Base Vacuum construction uses the theta Vector Up To Units th Zero of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseThetaVectorIsVacuumEvenRanks.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseThetaVectorIsVacuumEvenRanks.lean#L31-L61

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_99.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalBasisBlockVacuumLatticeBasisFamilyStatement
import Definitions.hex_bf.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeBasisCoordinateEqCoordinateEquStatement
import Definitions.hex_e9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeEqComapStandardLatticeStatement
import Definitions.hex_c1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLatticeEqComapBlockwiseLatticeStatement
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumCoordinateEquivIsometryStatement
import Definitions.hex_a8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaProductPowAlgebraicModulusOneAllStatement
import Definitions.hex_4f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVacuumEqKappaPowMulBlockKernelsStatement
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocksStatement
import Definitions.hex_0e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerComapLinearIsometryStatement
import Definitions.hex_60.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBasisThetaEqF0FormStatement
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open scoped BigOperators
open Classical
open GlobalTheory GlobalTheory.BaseVacuum

theorem GlobalTheory.BaseVacuum.thetaVectorUpToUnits_thZero_of_even : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), TaylorLogMetric.adm1 D → GL3Theta.InducedCMType D →
    TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.kc.YFinite → ∀ N N' : ℕ, Even N → Even N' →
    StandardLatticesGL3.ThetaVectorUpToUnits D (TaylorLogMetric.tor0 D cc δ) (B.ω₀ / 2) (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N') (B.thZero N N') := by sorry
