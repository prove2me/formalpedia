-- Prove2me | Theorems.hex_7b.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_gather_94bca14680b8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_gather_94bca14680b8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:13:10.736475+00:00
-- url     : https://prove2.me/theorems/7b30e823-3291-5dd1-a929-eddb40425cb0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step gather 94bca14680b8: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step gather 94bca14680b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step gather 94bca14680b8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step gather 94bca14680b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenKoszulStep.lean#L35-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenKoszulStep.lean#L35-L66

import Mathlib
import Definitions.hex_d9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenKoszulStep
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_11.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDoubleComplexVanish
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4b.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenKoszulStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenKoszulStep
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_gather_94bca14680b8 {V : Ideal (MRingOver S ι)} {α : K → ℤ} (h : KH.GeneratedV S V α) :
    ∃ (R : ℕ) (z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0),
      (∀ j, z j ∈ KH.cechZc ι (KH.quotPart S V) α 0) ∧
      ∀ I : KH.Cell K ι 0, ∃ u : Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V),
        (∀ j, u j ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I.1) (-α)) ∧ ∑ j, u j * z j I = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenKoszulStep».«gather» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_gather_94bca14680b8
