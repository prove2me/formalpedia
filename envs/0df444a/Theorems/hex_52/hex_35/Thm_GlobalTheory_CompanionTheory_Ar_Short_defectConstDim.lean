-- Prove2me | Theorems.hex_52.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Short_defectConstDim
-- name    : GlobalTheory.CompanionTheory.Ar.Short.defectConstDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:28:32.721315+00:00
-- url     : https://prove2.me/theorems/523564d5-847f-5294-bcac-8c1de6fe3feb
-- title:
--   Short: defect Const Dim
-- statement:
--   The Short construction uses the defect Const Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerSectionStatementHolds.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerSectionStatementHolds.lean#L43-L51

import Mathlib
import Definitions.hex_de.hex_07.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsGroupHomog
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_fb.hex_80.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IntStable
import Definitions.hex_59.hex_33.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ValNeBot
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_eb.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_DefiniteFormStabilizerFiniteAwayFromP
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_11.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMinusConeIntegralIndepStatement
import Definitions.hex_24.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMeasureOfProductStatement
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial

theorem GlobalTheory.CompanionTheory.Ar.Short.defectConstDim (e : ℕ) : DefectConstDim e := by sorry
