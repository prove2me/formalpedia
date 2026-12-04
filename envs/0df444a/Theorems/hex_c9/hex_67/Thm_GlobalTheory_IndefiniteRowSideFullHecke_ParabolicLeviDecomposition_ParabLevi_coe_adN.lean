-- Prove2me | Theorems.hex_c9.hex_67.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ParabolicLeviDecomposition_ParabLevi_coe_adN
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi.coe_adN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:46.06916+00:00
-- url     : https://prove2.me/theorems/c9674503-9452-5c03-bc48-0b8d6f280f32
-- title:
--   Parab Levi: coe ad N
-- statement:
--   The Parab Levi construction uses the coe ad N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L95-L96

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
open GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
variable {k : Type} [Field k] {r : ℕ} (P : ParabLevi k r)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi.coe_adN (q : P.M) (X : P.lieN) :
    (P.adN q X : Matrix (Fin r) (Fin r) k) = q.1.1 * X * (q.1⁻¹ : GL (Fin r) k).1 := by sorry
