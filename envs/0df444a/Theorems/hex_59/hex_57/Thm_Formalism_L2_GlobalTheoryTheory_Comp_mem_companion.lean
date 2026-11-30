-- Prove2me | Theorems.hex_59.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_companion
-- name    : Formalism.L2.GlobalTheoryTheory.Comp.mem_companion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:41:55.479272+00:00
-- url     : https://prove2.me/theorems/5957c83b-8d42-494d-a813-cf296fc70808
-- title:
--   Comp: mem companion
-- statement:
--   The Comp construction uses the mem companion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L107-L115

import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E} {N : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Comp.mem_companion (L D : Submodule (𝓞 E) S.V) (a : 𝓞 E) (y : S.V) :
    y ∈ L ⊔ Ideal.span {a} • D ↔ ∃ x ∈ L, ∃ b ∈ D, y = x + (a : E) • b := by sorry
