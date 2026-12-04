-- Prove2me | Theorems.hex_5e.hex_f0.Thm_GlobalTheory_GaussSeriesVacuum_fin_smul_of_fin
-- name    : GlobalTheory.GaussSeriesVacuum.fin_smul_of_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:16.435408+00:00
-- url     : https://prove2.me/theorems/5ef0db0c-ecd2-51f3-82e0-5de4a0fc3a20
-- title:
--   Gauss Series Vacuum: fin smul of fin
-- statement:
--   The Gauss Series Vacuum construction uses the fin smul of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPoincareSeriesThetaVacuum.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPoincareSeriesThetaVacuum.lean#L124-L125

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPointStatement
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefiniteStatement
import Definitions.hex_b5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GaussSeriesVacuum
open GlobalTheory.HeisenbergGaussianSeries GlobalTheory.SplitScalar GlobalTheory.VacuumO
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}

theorem GlobalTheory.GaussSeriesVacuum.fin_smul_of_fin {u : WO S T} (hu : u.map (infPart D) = 0) : (1 - realIdem D) • u = u := by sorry
