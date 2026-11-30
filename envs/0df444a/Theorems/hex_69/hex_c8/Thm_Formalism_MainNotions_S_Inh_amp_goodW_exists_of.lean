-- Prove2me | Theorems.hex_69.hex_c8.Thm_Formalism_MainNotions_S_Inh_amp_goodW_exists_of
-- name    : Formalism.MainNotions.S.Inh.amp_goodW_exists_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:39:18.337153+00:00
-- url     : https://prove2.me/theorems/69c830cb-0dba-5a07-bcc2-01b0c6b82073
-- title:
--   Inh: amp good W exists of
-- statement:
--   The Inh construction uses the amp good W exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L557-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L557-L577

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Inh.amp_goodW_exists_of (D : D7) (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (hθ : 0 < θ)
    (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    (hπ : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HType D.R.k D.R.rS z (uS D w τ))
    (hπ' : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HType D.R.k D.R.rS z (uS D w' τ))
    (hW : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HHaarW D.R.k D.R.rS z)
    (hG : amp_HHaarG D.R.k D.R.rS)
    (hQ : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HQuot D.R.k D.R.rS z) :
    ∃ W : LocW D.R.k D.R.rS, GoodW D τ w w' θ W := by sorry
