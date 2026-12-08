-- Prove2me | Theorems.hex_c1.hex_8e.Thm_GlobalTheory_CuspQuot_hasCuspImage_of_eigen
-- name    : GlobalTheory.CuspQuot.hasCuspImage_of_eigen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:24:10.995268+00:00
-- url     : https://prove2.me/theorems/c18ec897-6fd0-58a2-881d-9e12c2e2bb81
-- title:
--   Cusp Quot: has Cusp Image of eigen
-- statement:
--   The Cusp Quot construction uses the has Cusp Image of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChiDetSplitCentre.lean#L111-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChiDetSplitCentre.lean#L111-L148

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Polynomial Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.Central
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspQuot.hasCuspImage_of_eigen (H : ∀ (f : Sm E a) (c : ℂ), IsCuspForm f → f ≠ 0 →
    (∀ (t : ℝ) g, f.1 (splitCentre E a t * g) = Complex.exp (c * t) * f.1 g) → HasCuspImage f)
    {f : Sm E a} (h : IsCuspForm f) (h0 : f ≠ 0) : HasCuspImage f := by sorry
