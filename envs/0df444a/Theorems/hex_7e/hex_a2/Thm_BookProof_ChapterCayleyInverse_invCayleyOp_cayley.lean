-- Prove2me | Theorems.hex_7e.hex_a2.Thm_BookProof_ChapterCayleyInverse_invCayleyOp_cayley
-- name    : BookProof.ChapterCayleyInverse.invCayleyOp_cayley
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:42:06.013425+00:00
-- url     : https://prove2.me/theorems/7ea2d7bf-a362-4e0e-932b-eb478bba8f44
-- title:
--   `BookProof.ChapterCayleyInverse.invCayleyOp_cayley` (x : T.domain) (hmem : (x : H) ∈ invCayleyDomain (cayley T)) : invCayleyOp (cayley T) (oneSubU_cayley_injective T) ⟨(x : H), hme
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCayleyInverse`.
--
--   `BookProof.ChapterCayleyInverse.invCayleyOp_cayley` (x : T.domain) (hmem : (x : H) ∈ invCayleyDomain (cayley T)) : invCayleyOp (cayley T) (oneSubU_cayley_injective T) ⟨(x : H), hmem⟩ = T.op x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCayleyInverse.invCayleyOp_cayley`.

-- Generated from ChapterCayleyInverse.lean — theorem BookProof.ChapterCayleyInverse.invCayleyOp_cayley
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_da.hex_6a.Def_ChapterCayleyInverse
import Definitions.hex_da.hex_57.Def_ChapterCayleyTransform
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Theorems.hex_a4.hex_40.Thm_BookProof_ChapterCayleyInverse_oneSubU_cayley_injective
open BookProof.ChapterCayleyTransform
open BookProof.ChapterCayleyInverse


open scoped InnerProductSpace


open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent
open BookProof.ChapterCayleyTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (V : H ≃ₗᵢ[ℂ] H)
variable (hinj : Function.Injective (oneSubU V))
variable [CompleteSpace H]
variable (T : UnboundedSelfAdjoint H)

theorem BookProof.ChapterCayleyInverse.invCayleyOp_cayley (x : T.domain) (hmem : (x : H) ∈ invCayleyDomain (cayley T)) :
    invCayleyOp (cayley T) (oneSubU_cayley_injective T) ⟨(x : H), hmem⟩ = T.op x := by sorry
