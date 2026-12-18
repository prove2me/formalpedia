-- Prove2me | Theorems.hex_5e.hex_ba.Thm_GlobalTheory_T_pol_data_so_theta_continuous
-- name    : GlobalTheory.T.pol_data_so_theta_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:16:21.54645+00:00
-- url     : https://prove2.me/theorems/5eba6df2-5de5-50e7-b88b-36f732f6d094
-- title:
--   T: pol data so theta continuous
-- statement:
--   The T construction uses the pol data so theta continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataSoThetaContinuousStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataSoThetaContinuousStatement.lean#L11-L12

import Mathlib
import Definitions.hex_e2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoThetaContinuous
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoThetaContinuousStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pol_data_so_theta_continuous : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ Φ ∈ PolData B M ⊓ M.So B.ψ B.τ₁, Continuous (M.I om Φ) := by sorry
