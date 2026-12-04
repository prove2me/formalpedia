-- Prove2me | Theorems.hex_4d.hex_18.Thm_Formalism_L2_SG_Closed_FixedDimCols_holds
-- name    : Formalism.L2.SG.Closed.FixedDimCols_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:05:20.312332+00:00
-- url     : https://prove2.me/theorems/4d18a3ea-6fec-597c-9364-3b36b57c27b4
-- title:
--   Closed: Fixed Dim Cols holds
-- statement:
--   The Closed construction uses the Fixed Dim Cols holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/DensInertDisplayHolds.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/DensInertDisplayHolds.lean#L86-L90

import Definitions.hex_55.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ColsDim
import Definitions.hex_c8.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DensExact
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Definitions.hex_a4.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_MassRatio
import Definitions.hex_a2.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMDegEq
import Definitions.hex_d9.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMDiscSq
import Definitions.hex_03.hex_f7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMEulerEq
import Definitions.hex_3f.hex_a5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdRedOne
import Definitions.hex_09.hex_64.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagRelevScalar
import Definitions.hex_20.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RootUnitModP
import Definitions.hex_ae.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitNormRoot
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_86.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensSplit
import Definitions.hex_bc.hex_91.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagGramNonneg
import Definitions.hex_7e.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiaFixDim
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.FixedDimCols_holds {X : Formalism.L2.Col.Fields} {Pr : Formalism.L2.Col.Primes X} {R : Ranks}
    (W : Formalism.L2.Col.Wts X Pr.Word R) (Ch : Formalism.L2.Col.Chars X Pr R.m)
    (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (P : ↥(Pr.vT u)) :
    Formalism.L2.SG.DiamondFree.FixedDimCols W Ch u P := by sorry
