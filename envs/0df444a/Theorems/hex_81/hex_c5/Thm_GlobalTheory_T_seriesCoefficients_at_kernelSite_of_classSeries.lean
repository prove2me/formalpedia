-- Prove2me | Theorems.hex_81.hex_c5.Thm_GlobalTheory_T_seriesCoefficients_at_kernelSite_of_classSeries
-- name    : GlobalTheory.T.seriesCoefficients_at_kernelSite_of_classSeries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:43:24.41907+00:00
-- url     : https://prove2.me/theorems/81c53c3f-e115-5cad-a46b-ac2805650dd4
-- title:
--   T: series Coefficients at kernel Site of class Series
-- statement:
--   The T construction uses the series Coefficients at kernel Site of class Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SeriesCoefficientsAtKernelSiteOfClassSeriesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SeriesCoefficientsAtKernelSiteOfClassSeriesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_02.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SeriesCoefficientsAtKernelSiteOfClassSeries
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_5f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SeriesCoefficientsAtKernelSiteOfClassSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seriesCoefficients_at_kernelSite_of_classSeries : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => ∀ (d : Dec J std) (ι : ℂ →+* ℂ_[D.what₂.places.resChar w]) j (hN : RankTie (sysS H X std) D j), TieSerH S.Y t u μ (clsAt X H) (fun j => clsAt X H (j + 1)) ι (fun j La La' => resV (kapOf (sysS H X std) (hT.gat_pos u w hg) j) (d.gS S ι j La La')) (d.sH S ι) j (eIdx (sysS H X std) D (hT.gat_pos u w hg) j hN)) := by sorry
