-- Prove2me | Theorems.hex_97.hex_05.Thm_GlobalTheory_ThK_IsoCoset_mem_closure_iff
-- name    : GlobalTheory.ThK.IsoCoset.mem_closure_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:12:19.538695+00:00
-- url     : https://prove2.me/theorems/9705599e-3d7b-547d-bf87-9ab72f40059c
-- title:
--   Iso Coset: mem closure iff
-- statement:
--   The Iso Coset construction uses the mem closure iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCosetParametrization.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCosetParametrization.lean#L41-L48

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

theorem GlobalTheory.ThK.IsoCoset.mem_closure_iff (v : Fin n → AE F E) (g : UA σ J) :
    g ∈ Subgroup.closure {g : UA σ J | mat g *ᵥ v = v} ↔ mat g *ᵥ v = v := by sorry
