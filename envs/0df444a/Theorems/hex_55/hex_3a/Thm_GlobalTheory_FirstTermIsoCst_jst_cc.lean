-- Prove2me | Theorems.hex_55.hex_3a.Thm_GlobalTheory_FirstTermIsoCst_jst_cc
-- name    : GlobalTheory.FirstTermIsoCst.jst_cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:16:49.467972+00:00
-- url     : https://prove2.me/theorems/553a35f4-b085-5b3e-9f1c-aa3d437b2f2e
-- title:
--   First Term Iso Cst: jst cc
-- statement:
--   The First Term Iso Cst construction uses the jst cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentSiegelCols.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentSiegelCols.lean#L28-L32

import Mathlib
import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnisoClauseOfFirstTerm
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_01.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentSiegelCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FirstTermIsoCst
variable (D : D7) {n : ℕ}

theorem GlobalTheory.FirstTermIsoCst.jst_cc (i k : Fin n) : StdUnn.Jst D n (Fin.castAdd n i) (Fin.castAdd n k) = 0 := by sorry
