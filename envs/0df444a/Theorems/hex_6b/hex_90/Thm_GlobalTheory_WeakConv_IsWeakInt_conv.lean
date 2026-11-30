-- Prove2me | Theorems.hex_6b.hex_90.Thm_GlobalTheory_WeakConv_IsWeakInt_conv
-- name    : GlobalTheory.WeakConv.IsWeakInt.conv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:19:58.601025+00:00
-- url     : https://prove2.me/theorems/6b90df85-7a6a-55c4-b19f-f865dd60afbc
-- title:
--   Is Weak Int: conv
-- statement:
--   The Is Weak Int construction uses the conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightConvUniqueAddSmulMulComm.lean#L47-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightConvUniqueAddSmulMulComm.lean#L47-L84

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepresentationUnitaryMulContinuous
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SecondCountableFiniteAdelicUnitaryPoints
import Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvUniqueAddSmulMulComm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.WeakConv
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (μ : Measure G) (π : G → (H →L[ℂ] H))
variable {μ π}

theorem GlobalTheory.WeakConv.IsWeakInt.conv [SigmaFinite μ] [μ.IsMulLeftInvariant]
    (hm : ∀ g h, π (g * h) = (π g).comp (π h))
    (hn : ∀ g y, ‖π g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => π g y)
    {e e' : G → ℂ} {T T' : H →L[ℂ] H} (h : IsWeakInt μ π e T) (h' : IsWeakInt μ π e' T') :
    IsWeakInt μ π (fun k => ∫ g, e g * e' (g⁻¹ * k) ∂μ) (T.comp T') := by sorry
