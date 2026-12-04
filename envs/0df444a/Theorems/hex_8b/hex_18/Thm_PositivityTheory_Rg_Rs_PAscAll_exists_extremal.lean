-- Prove2me | Theorems.hex_8b.hex_18.Thm_PositivityTheory_Rg_Rs_PAscAll_exists_extremal
-- name    : PositivityTheory.Rg.Rs.PAscAll.exists_extremal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:53:26.672692+00:00
-- url     : https://prove2.me/theorems/8b18e97b-929a-529f-842c-6ded0bf4d720
-- title:
--   PAsc All: exists extremal
-- statement:
--   The PAsc All construction uses the exists extremal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PAscAll.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PAscAll.lean#L22-L45

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_07.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PAscAll
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PAscAll
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.PAscAll.exists_extremal (hF : ExpFin) (hN : ExpNeg) {N : ℕ} (V : Submodule ℂ (Sm E N)) (hV : IsDiscrete V)
    (hne : ∃ r, 0 < r ∧ r < N ∧ (ExpV r V).Nonempty) :
    ∃ (r : ℕ) (c : ℂ) (lam : ℝ), 0 < r ∧ r < N ∧ c ∈ ExpV r V ∧ 0 < lam ∧
      pE E N r c = -lam * (r * ((N : ℝ) - r)) ∧
      ∀ m, 0 < m → m < N → ∀ c' ∈ ExpV m V, pE E N m c' ≤ -lam * (m * ((N : ℝ) - m)) := by sorry
