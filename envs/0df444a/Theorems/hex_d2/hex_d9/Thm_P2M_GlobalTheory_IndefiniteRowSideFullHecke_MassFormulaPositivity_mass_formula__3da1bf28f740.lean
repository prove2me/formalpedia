-- Prove2me | Theorems.hex_d2.hex_d9.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_MassFormulaPositivity_mass_formula__3da1bf28f740
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_MassFormulaPositivity_mass_formula__3da1bf28f740
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:20:24.221127+00:00
-- url     : https://prove2.me/theorems/d2d9b6fd-dae7-5435-b2f3-1602c79d229a
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Mass Formula Positivity mass formula  3da1bf28f740: P2 M Global Theory Indefinite Row Side Full Hecke Mass Formula Positivity mass formula  3da1bf28f7
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Mass Formula Positivity mass formula  3da1bf28f740 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Mass Formula Positivity mass formula  3da1bf28f740 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/MassFormulaPositivity.lean#L75-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/MassFormulaPositivity.lean#L75-L93

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MassFormulaPositivity
open NumberField Formalism.BasicNotions

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_MassFormulaPositivity_mass_formula__3da1bf28f740 (D : D7) : letI := D.host.cmStar
    ∀ W : HSpace D.host.E, W.SigOK → (∀ τ : D.host.E →+* ℂ, W.sig τ = (2, 0)) →
      (∃ s, Formalism.ThetaLiftIndependence.IsClassReps W.hT W.L0 s) ∧
      (∀ L ∈ Formalism.HermitianLatticesTheory.genus W.hT W.L0, 0 < Nat.card (Formalism.ThetaLiftIndependence.autL W.hT L)) ∧
      (∀ s, Formalism.ThetaLiftIndependence.IsClassReps W.hT W.L0 s →
        Formalism.HermitianLatticesTheory.mass W.hT W.L0 = ∑ L ∈ s, ((Nat.card (Formalism.ThetaLiftIndependence.autL W.hT L) : ℕ) : ℝ)⁻¹) ∧
      0 < Formalism.HermitianLatticesTheory.mass W.hT W.L0 := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«MassFormulaPositivity».«mass_formula₂» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_MassFormulaPositivity_mass_formula__3da1bf28f740
