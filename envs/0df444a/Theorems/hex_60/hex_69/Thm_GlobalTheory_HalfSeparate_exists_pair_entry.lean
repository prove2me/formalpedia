-- Prove2me | Theorems.hex_60.hex_69.Thm_GlobalTheory_HalfSeparate_exists_pair_entry
-- name    : GlobalTheory.HalfSeparate.exists_pair_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:06:02.885708+00:00
-- url     : https://prove2.me/theorems/60694b7f-2fe1-53a7-af5f-c9309f802c76
-- title:
--   Half Separate: exists pair entry
-- statement:
--   The Half Separate construction uses the exists pair entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOpenSubgroupHalfCharactersSeparate.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOpenSubgroupHalfCharactersSeparate.lean#L26-L55

import Mathlib
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfSymplZeroRight
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Definitions.hex_5c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenSubgroupHalfCharactersSeparate
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfSeparate
open GlobalTheory.IdemModTwo
set_option maxHeartbeats 1000000

theorem GlobalTheory.HalfSeparate.exists_pair_entry {D : D7} {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F)}
    {e : AE D} (he : SplitAt D v e) (W : HSp D) {r : ℕ} (p : Fin W.rank) (q : Fin r) (c : Fv D.host.F v) :
    ∃ a : Mx D W.rank r, IsHalf e a ∧ ∀ t : Mx D W.rank r,
      halfPair W a t = incA D D.host.xi0⁻¹ * fj D (singleV D.host.F v c) * cA D e * t p q := by sorry
