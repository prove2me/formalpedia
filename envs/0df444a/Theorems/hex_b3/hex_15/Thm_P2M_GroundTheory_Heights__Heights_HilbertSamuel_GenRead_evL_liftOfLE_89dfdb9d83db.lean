-- Prove2me | Theorems.hex_b3.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_liftOfLE_89dfdb9d83db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_liftOfLE_89dfdb9d83db
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:33:20.319138+00:00
-- url     : https://prove2.me/theorems/b315e70b-dc1a-5493-8e4f-d0342a46fa25
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L lift Of LE 89dfdb9d83db: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L lift Of LE 89dfdb9d83db
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L lift Of LE 89dfdb9d83db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L lift Of LE 89dfdb9d83db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L110-L118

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_liftOfLE_89dfdb9d83db {T T' : Submonoid (MRingOver ℚ ι)} (hle : T ≤ T') (hT' : ∀ t ∈ T', aeval y t ≠ 0)
    (x : LocalizedModule T (MRingOver ℚ ι ⧸ KH.genIdeal y)) :
    evL y T' (LocalizedModule.liftOfLE T T' hle x) = evL y T x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«evL_liftOfLE» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_liftOfLE_89dfdb9d83db
