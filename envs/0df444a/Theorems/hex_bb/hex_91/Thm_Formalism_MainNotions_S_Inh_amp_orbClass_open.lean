-- Prove2me | Theorems.hex_bb.hex_91.Thm_Formalism_MainNotions_S_Inh_amp_orbClass_open
-- name    : Formalism.MainNotions.S.Inh.amp_orbClass_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:21.735628+00:00
-- url     : https://prove2.me/theorems/bb91a409-4fbd-5601-b431-9cb4badb9948
-- title:
--   Inh: amp orb Class open
-- statement:
--   The Inh construction uses the amp orb Class open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L747-L781
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L747-L781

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

theorem Formalism.MainNotions.S.Inh.amp_orbClass_open {k r : ℕ} (L : LocBessel k r) (γ : Point ℂ (r + 1)) (g : Mx k r) (hg : IsPtRep L γ g)
    (hinv : g⁻¹ * g = 1) (hp : rootPat γ = ∅) (hR : RStab k r g = {1}) :
    IsPtRep L γ g ∧ IsRelStab L g ∧ IsRootMeas L γ g (Measure.dirac (fun i j => (1 : Mx k r) i j)) ∧
      IsOrbQuot L g (Measure.dirac (fun i j => (1 : Mx k r) i j)) (pairMeas L) := by sorry
