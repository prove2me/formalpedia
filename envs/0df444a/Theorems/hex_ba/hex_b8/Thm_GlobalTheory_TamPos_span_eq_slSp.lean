-- Prove2me | Theorems.hex_ba.hex_b8.Thm_GlobalTheory_TamPos_span_eq_slSp
-- name    : GlobalTheory.TamPos.span_eq_slSp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:07:15.238393+00:00
-- url     : https://prove2.me/theorems/bab89f89-f775-433b-bb6a-61f2a16d1ce9
-- title:
--   Tam Pos: span eq sl Sp
-- statement:
--   The Tam Pos construction uses the span eq sl Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L180-L188

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
local notation "F" => maximalRealSubfield E

theorem GlobalTheory.TamPos.span_eq_slSp (G : Matrix (Fin r) (Fin r) E) (hG : G.det ≠ 0) (Λ : Submodule (𝓞 E) (Fin r → E))
    (e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E) (he : ∀ i, e i ∈ lieLat G Λ)
    (hli : LinearIndependent F e) : Submodule.span F (Set.range e) = slSp G := by sorry
