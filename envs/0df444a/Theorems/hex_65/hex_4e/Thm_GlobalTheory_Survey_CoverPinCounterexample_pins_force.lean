-- Prove2me | Theorems.hex_65.hex_4e.Thm_GlobalTheory_Survey_CoverPinCounterexample_pins_force
-- name    : GlobalTheory.Survey.CoverPinCounterexample.pins_force
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:54.971696+00:00
-- url     : https://prove2.me/theorems/654edd71-0321-561d-893c-b5d16e6a4733
-- title:
--   Cover Pin Counterexample: pins force
-- statement:
--   The Cover Pin Counterexample construction uses the pins force property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/ExistsCovPinIff.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/ExistsCovPinIff.lean#L110-L117

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {C : Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}

theorem GlobalTheory.Survey.CoverPinCounterexample.pins_force (O : OMDat C R i Tp tup) {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ ι x₀} (h : O.Pins κ v₀ ι x₀) (t : Tp)
    (PP : Formalism.L2.DIV.Pl D.host.E) (hPP : PP ∈ R.Q (tup t)) :
    ((C.Q.l.M : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ∧
      (∃ a ∈ Algebra.adjoin ℤ {C.Q.H.w0}, a ∈ PP.asIdeal ∧ C.Q.H.bar a ∉ PP.asIdeal) ∧
      ∀ q : ℕ, q.Prime → (q : 𝓞 D.host.E) ∈ PP.asIdeal → zeta q ∈ O.c'.F ∧ q - 1 ≤ Module.finrank ℚ O.c'.F := by sorry
