-- Prove2me | Theorems.hex_6f.hex_45.Thm_GlobalTheory_ColNorms_IndPres_pres_of_finset
-- name    : GlobalTheory.ColNorms.IndPres.pres_of_finset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:13.333322+00:00
-- url     : https://prove2.me/theorems/6f4535eb-9fd3-5f35-aaa5-9be8599e507b
-- title:
--   Ind Pres: pres of finset
-- statement:
--   The Ind Pres construction uses the pres of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetIndicatorThetaTorsionTranslates.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetIndicatorThetaTorsionTranslates.lean#L118-L129

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexOfLeNsmul
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.IndPres
open Formalism.L2.Th1.H

theorem GlobalTheory.ColNorms.IndPres.pres_of_finset (D : D7) (T : TaylorLogMetric.Tor D) {a b : ℕ} (L : Submodule (𝓞 D.host.E) (Fin a → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)) (G F : TaylorLogMetric.VC D a b → ℂ) (n : ℝ) {α : Type} (R : Finset α) (r : α → ℂ)
    (y : α → TaylorLogMetric.VC D a b) (hr : ∀ x ∈ R, Sm (r x)) (hy : ∀ x ∈ R, StandardLatticesGL3.LaQ D T L L' (y x)) (hn : (R.card : ℝ) ≤ n)
    (hF : ∀ w, F w = ∑ x ∈ R, r x * TaylorLogMetric.U D T (y x) G w) : Pres D T L L' G F n := by sorry
