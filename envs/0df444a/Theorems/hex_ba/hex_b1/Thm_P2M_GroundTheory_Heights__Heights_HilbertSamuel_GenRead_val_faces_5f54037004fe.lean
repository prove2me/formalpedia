-- Prove2me | Theorems.hex_ba.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_faces_5f54037004fe
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_faces_5f54037004fe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:55.617006+00:00
-- url     : https://prove2.me/theorems/bab1a8ad-dd23-511f-a094-1db9777d89d0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val faces 5f54037004fe: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val faces 5f54037004fe
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val faces 5f54037004fe construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val faces 5f54037004fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L243-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L243-L332

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_faces_5f54037004fe (z : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0)
    (hz : KH.cechD ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0 z = 0) (I : KH.Cell K ι 1)
    (hIy : ∀ k, ∀ i ∈ I.1 k, y ⟨k, i⟩ ≠ 0) (k0 : K) (i1 i2 : ι k0) (hlt : i1 < i2)
    (hI : I.1 k0 = {i1, i2}) (hrest : ∀ k ≠ k0, (I.1 k).card = 1) (J1 J2 : KH.Cell K ι 0)
    (hJ1 : J1.1 = Function.update I.1 k0 ((I.1 k0).erase i1))
    (hJ2 : J2.1 = Function.update I.1 k0 ((I.1 k0).erase i2)) :
    val y z J1 = val y z J2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«val_faces» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_faces_5f54037004fe
