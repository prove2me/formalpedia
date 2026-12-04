-- Prove2me | Theorems.hex_77.hex_e2.Thm_GlobalTheory_TruncKer_exists_Yfam_eq
-- name    : GlobalTheory.TruncKer.exists_Yfam_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:11.992128+00:00
-- url     : https://prove2.me/theorems/77e252b8-298e-504e-9618-e89e34635c94
-- title:
--   Trunc Ker: exists Yfam eq
-- statement:
--   The Trunc Ker construction uses the exists Yfam eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L340-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L340-L346

import Mathlib
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LinearIndependentE
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletion
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MulMemRiemannRochSpaceAdd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.Chamber GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct NNReal Classical
open GlobalTheory GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {Φ : WittFrame V} {K : Subgroup (GA D V)}

theorem GlobalTheory.TruncKer.exists_Yfam_eq {Q : Finset (SV (wittIndex V))} (h : IsPar Q) : ∃ π ε w, Φ.IsWeylRep D.sp.cm π ε w ∧
    Q ⊆ weylPar π ε ∧ ∀ x T, Yfam Φ K x T Q = pr Q (Ys Φ K π ε w x T) := by sorry
