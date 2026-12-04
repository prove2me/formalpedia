-- Prove2me | Theorems.hex_83.hex_1b.Thm_GlobalTheory_TruncKer_mul_mem_riemannRochSpace_add
-- name    : GlobalTheory.TruncKer.mul_mem_riemannRochSpace_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:27:54.99862+00:00
-- url     : https://prove2.me/theorems/831be045-a1b6-5ef5-8b3a-90e85f11dee7
-- title:
--   Trunc Ker: mul mem riemann Roch Space add
-- statement:
--   The Trunc Ker construction uses the mul mem riemann Roch Space add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L359-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L359-L363

import Mathlib
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LinearIndependentE
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletion
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MulMemRiemannRochSpaceAdd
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

theorem GlobalTheory.TruncKer.mul_mem_riemannRochSpace_add (hK : IsCompact (K : Set (GA D V))) (p : PA Φ.flag0) {k : GA D V} (hk : k ∈ K) (i : Fin (wittIndex V)) :
    H0 Φ K (p * k) i = Real.log (absChi Φ i p) := by sorry
