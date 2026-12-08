-- Prove2me | Theorems.hex_b2.hex_d0.Thm_GlobalTheory_CompanionTheory_PiVec_sizeTor
-- name    : GlobalTheory.CompanionTheory.PiVec.sizeTor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:18:20.637123+00:00
-- url     : https://prove2.me/theorems/b2d0026e-49c8-554d-b8d8-f4a53654238f
-- title:
--   Pi Vec: size Tor
-- statement:
--   The Pi Vec construction uses the size Tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeTor.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeTor.lean#L16-L32

import Mathlib
import Definitions.hex_fb.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCoordinatesBoundedRise
import Definitions.hex_84.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeFinitePlaces
import Definitions.hex_6c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugatePlacesFacts
import Definitions.hex_bd.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeTor
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1 PositivityTheory.Rg.BcB.Desc
open GroundTheory.Automorphic.Reduction (adelicBorel maxCompact posIdele diagUnits)
open scoped ENNReal
attribute [local instance] borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiVec

theorem GlobalTheory.CompanionTheory.PiVec.sizeTor : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ω : Set (GA E n)), IsCompact ω → ∃ A : ℝ, 0 ≤ A ∧
    ∀ b ∈ ω, ∀ x : Fin n → ℝ, ∀ k ∈ maxCompact (K := E) (n := n),
      logSize (b * An.tor E x * k) ≤ A + 2 * Module.finrank ℚ E * ‖x‖ := by sorry
