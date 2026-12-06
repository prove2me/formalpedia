-- Prove2me | Theorems.hex_82.hex_ce.Thm_GlobalTheory_ThK_IsoCoset_mat_one_vec
-- name    : GlobalTheory.ThK.IsoCoset.mat_one_vec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:06:16.671878+00:00
-- url     : https://prove2.me/theorems/82ce280d-5ab0-50ae-b596-3976aa4160a7
-- title:
--   Iso Coset: mat one vec
-- statement:
--   The Iso Coset construction uses the mat one vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCosetParametrization.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCosetParametrization.lean#L31-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrization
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoCoset
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]

theorem GlobalTheory.ThK.IsoCoset.mat_one_vec (v : Fin n → AE F E) : mat (1 : UA σ J) *ᵥ v = v := by sorry
