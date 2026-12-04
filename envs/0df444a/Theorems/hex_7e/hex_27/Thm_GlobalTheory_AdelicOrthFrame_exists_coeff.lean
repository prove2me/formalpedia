-- Prove2me | Theorems.hex_7e.hex_27.Thm_GlobalTheory_AdelicOrthFrame_exists_coeff
-- name    : GlobalTheory.AdelicOrthFrame.exists_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:18.860036+00:00
-- url     : https://prove2.me/theorems/7e2751a5-2fbe-5785-a722-539df2936e71
-- title:
--   Adelic Orth Frame: exists coeff
-- statement:
--   The Adelic Orth Frame construction uses the exists coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L66-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L66-L105

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_LatticeLocalGlobal_exists_coeff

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

theorem GlobalTheory.AdelicOrthFrame.exists_coeff {k : ℕ} (x : Fin k → 𝓞 E) (hx : Submodule.span ℤ (Set.range x) = ⊤)
    (v : HeightOneSpectrum (𝓞 𝔽)) {z : LocAlg v} (hz : z ∈ locOrder v) :
    ∃ a : Fin k → v.adicCompletionIntegers 𝔽, z = ∑ j, ((a j : v.adicCompletion 𝔽) ⊗ₜ (x j : E) : LocAlg v) := by sorry
