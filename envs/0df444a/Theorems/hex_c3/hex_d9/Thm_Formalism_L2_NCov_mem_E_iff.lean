-- Prove2me | Theorems.hex_c3.hex_d9.Thm_Formalism_L2_NCov_mem_E_iff
-- name    : Formalism.L2.NCov.mem_E_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:59:58.143057+00:00
-- url     : https://prove2.me/theorems/c3d9d840-79cc-5a01-87bb-adfe2708f9e6
-- title:
--   NCov: mem E iff
-- statement:
--   The NCov construction uses the mem E iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L24-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L24-L47

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

theorem Formalism.L2.NCov.mem_E_iff {S : Set (End K V)} (ψ : Algebra.adjoin O S →ₐ[O] O) (z : V) :
    z ∈ E (Algebra.adjoin O S) ψ ↔
      ∀ s (hs : s ∈ S), s z = pt ψ ⟨s, Algebra.subset_adjoin hs⟩ • z := by sorry
