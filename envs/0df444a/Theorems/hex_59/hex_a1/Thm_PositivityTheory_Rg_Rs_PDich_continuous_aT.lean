-- Prove2me | Theorems.hex_59.hex_a1.Thm_PositivityTheory_Rg_Rs_PDich_continuous_aT
-- name    : PositivityTheory.Rg.Rs.PDich.continuous_aT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:34:33.443482+00:00
-- url     : https://prove2.me/theorems/59a11e15-4dc6-5996-a4bf-d9eba26cbb06
-- title:
--   PDich: continuous a T
-- statement:
--   The PDich construction uses the continuous a T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/ContinuousAT.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/ContinuousAT.lean#L17-L41

import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_28.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ContinuousAT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PDich
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a N : ℕ}
open PExpFin

theorem PositivityTheory.Rg.Rs.PDich.continuous_aT (F : Sm E N) (r : ℕ) (g : GA E N) : Continuous fun t : ℝ => F.1 (aT E N r t * g) := by sorry
