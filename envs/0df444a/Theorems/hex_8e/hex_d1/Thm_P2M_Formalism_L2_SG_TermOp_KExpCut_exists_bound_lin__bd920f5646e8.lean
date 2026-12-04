-- Prove2me | Theorems.hex_8e.hex_d1.Thm_P2M_Formalism_L2_SG_TermOp_KExpCut_exists_bound_lin__bd920f5646e8
-- name    : P2M_Formalism_L2_SG_TermOp_KExpCut_exists_bound_lin__bd920f5646e8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:08.845155+00:00
-- url     : https://prove2.me/theorems/8ed10aa9-2b8e-528f-b4a5-c4d572caa2eb
-- title:
--   P2 M Formalism L2 SG Term Op KExp Cut exists bound lin  bd920f5646e8: P2 M Formalism L2 SG Term Op KExp Cut exists bound lin  bd920f5646e8
-- statement:
--   The P2 M Formalism L2 SG Term Op KExp Cut exists bound lin  bd920f5646e8 construction uses the P2 M Formalism L2 SG Term Op KExp Cut exists bound lin  bd920f5646e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L260-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L260-L263

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting

theorem P2M_Formalism_L2_SG_TermOp_KExpCut_exists_bound_lin__bd920f5646e8 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖L x‖ ≤ C * ‖x‖ := by sorry

alias «Formalism».«L2».«SG».«TermOp».«KExpCut».«exists_bound_lin'» := P2M_Formalism_L2_SG_TermOp_KExpCut_exists_bound_lin__bd920f5646e8
