-- Prove2me | Theorems.hex_55.hex_bc.Thm_GlobalTheory_AdelicOrthFrame_ev_sigR
-- name    : GlobalTheory.AdelicOrthFrame.ev_sigR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:12.632413+00:00
-- url     : https://prove2.me/theorems/55bc1d5e-f389-53e3-bcb3-1c4bd170e007
-- title:
--   Adelic Orth Frame: ev sig R
-- statement:
--   The Adelic Orth Frame construction uses the ev sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L43-L48

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelicOrthFrame
open GlobalTheory.SelfDualGenus ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
local notation "𝔽" => maximalRealSubfield E
local notation "𝔸" => E ⊗[maximalRealSubfield E] Formalism.L2.Herm.Af (maximalRealSubfield E)
local notation "𝕆" => Formalism.L2.Herm.intAf (maximalRealSubfield E) E

theorem GlobalTheory.AdelicOrthFrame.ev_sigR (hc : CMData 𝔽 E) (v : HeightOneSpectrum (𝓞 𝔽)) (z : 𝔸) :
    ev v (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af 𝔽) z) = locConj v (ev v z) := by sorry
