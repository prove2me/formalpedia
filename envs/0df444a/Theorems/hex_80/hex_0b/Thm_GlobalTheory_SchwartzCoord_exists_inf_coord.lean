-- Prove2me | Theorems.hex_80.hex_0b.Thm_GlobalTheory_SchwartzCoord_exists_inf_coord
-- name    : GlobalTheory.SchwartzCoord.exists_inf_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:03:51.678253+00:00
-- url     : https://prove2.me/theorems/800b35dc-4f73-563d-b091-1eca7b4de2df
-- title:
--   Schwartz Coord: exists inf coord
-- statement:
--   The Schwartz Coord construction uses the exists inf coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchACompCoordEq.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchACompCoordEq.lean#L19-L30

import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_be.hex_0c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilEisensteinSiegelConvergence_9e61607c922ca902
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_55.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicStd_5290b2009c8cdb6e
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCoordinatesInInfiniteFamily
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchACompCoordEq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SchwartzCoord
variable {D : D7}

theorem GlobalTheory.SchwartzCoord.exists_inf_coord {m n d : ℕ} (ε : Module.Basis (Fin d) D.host.F D.host.E)
    (y : Fin m × Fin n × Fin d → mixedEmbedding.mixedSpace D.host.F) :
    ∃ x : Mx D m n, (fun p => InfiniteAdeleRing.ringEquiv_mixedSpace D.host.F (coord ε x p).1) = y := by sorry
