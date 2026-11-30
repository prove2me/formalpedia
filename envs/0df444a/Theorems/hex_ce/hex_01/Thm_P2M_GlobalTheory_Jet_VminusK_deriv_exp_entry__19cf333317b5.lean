-- Prove2me | Theorems.hex_ce.hex_01.Thm_P2M_GlobalTheory_Jet_VminusK_deriv_exp_entry__19cf333317b5
-- name    : P2M_GlobalTheory_Jet_VminusK_deriv_exp_entry__19cf333317b5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:56.939134+00:00
-- url     : https://prove2.me/theorems/ce019925-4a4f-533d-b49d-8dda475cd24c
-- title:
--   P2 M Global Theory Jet Vminus K deriv exp entry  19cf333317b5: P2 M Global Theory Jet Vminus K deriv exp entry  19cf333317b5
-- statement:
--   The P2 M Global Theory Jet Vminus K deriv exp entry  19cf333317b5 construction uses the P2 M Global Theory Jet Vminus K deriv exp entry  19cf333317b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivExpEntry.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivExpEntry.lean#L57-L66

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsoPartStable
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_ca.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivExpEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.VminusK
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem P2M_GlobalTheory_Jet_VminusK_deriv_exp_entry__19cf333317b5 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • Y) i j)
      ((Y * NormedSpace.exp ((s : ℂ) • Y)) i j) s := by sorry

alias «GlobalTheory».«Jet».«VminusK».«deriv_exp_entry'» := P2M_GlobalTheory_Jet_VminusK_deriv_exp_entry__19cf333317b5
