-- Prove2me | Theorems.hex_a1.hex_3c.Thm_GlobalTheory_T_siegelWeil_anisotropic_global_form_of_doubling
-- name    : GlobalTheory.T.siegelWeil_anisotropic_global_form_of_doubling
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T21:50:42.503572+00:00
-- url     : https://prove2.me/theorems/a13cf9db-d114-5c2d-a3f4-85fae028e352
-- title:
--   T: siegel Weil anisotropic global form of doubling
-- statement:
--   The T construction uses the siegel Weil anisotropic global form of doubling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilAnisotropicGlobalFormOfDoublingStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilAnisotropicGlobalFormOfDoublingStatement.lean#L15-L16

import Mathlib
import Definitions.hex_47.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoubling
import Definitions.hex_1d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFormAniso
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoublingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelWeil_anisotropic_global_form_of_doubling : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.DoublingMethod → ∀ D : D7, GlobalTheory.BottomRallis.SiegelWeilFockAniso D → GlobalTheory.BottomRallis.GlobalFormAniso D := by sorry
