-- Prove2me | Theorems.hex_ab.hex_73.Thm_Formalism_MainNotions_LeviCoordinates_mem_discrete_params_iff
-- name    : Formalism.MainNotions.LeviCoordinates.mem_discrete_params_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:34.25904+00:00
-- url     : https://prove2.me/theorems/ab731638-536a-4302-8238-1116d543e9d7
-- title:
--   Levi Coordinates: mem discrete params iff
-- statement:
--   The Levi Coordinates construction uses the mem discrete params iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L40-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L40-L66

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH

theorem Formalism.MainNotions.LeviCoordinates.mem_discrete_params_iff {D : D7} (P : TPar D) (j : ℕ) (τ : D.what₂.Tau) (x : ℚ × Bool) (hx : x ∈ P.Dpar j τ) :
    ∃ w : ℚ, x.1 = w + (if Odd j then P.eta τ else 0) ∧
      ((x.2 = true ∧ ∃ i, w = P.v τ i) ∨
        (∃ i : Fin D.R.m, w = -P.b τ i ∧ (x.2 = true ↔ (i.1 ≤ j ∨ Even (i.1 - j)))) ∨
        (x.2 = true ∧ ∃ i : Fin D.R.m, i.1 < j ∧ ∃ a : ℕ, a < P.t ∧ w = -P.e τ i + ((P.t : ℚ) - 1) / 2 - a)) := by sorry
