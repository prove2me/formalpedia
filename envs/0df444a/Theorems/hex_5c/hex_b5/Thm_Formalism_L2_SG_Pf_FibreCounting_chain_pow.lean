-- Prove2me | Theorems.hex_5c.hex_b5.Thm_Formalism_L2_SG_Pf_FibreCounting_chain_pow
-- name    : Formalism.L2.SG.Pf.FibreCounting.chain_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:20:54.291422+00:00
-- url     : https://prove2.me/theorems/5cb56c29-c81d-5057-8450-6a40d9e6176a
-- title:
--   Fibre Counting: chain pow
-- statement:
--   The Fibre Counting construction uses the chain pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/OrthXflagMaps.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/OrthXflagMaps.lean#L71-L81

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}

theorem Formalism.L2.SG.Pf.FibreCounting.chain_pow (hn : n ∈ NLam Λ F) (j : ℕ) :
    ∀ i, ∀ x ∈ chainC F (i + j), (((n : S.V →ₗ[E] S.V) - 1) ^ j) x ∈ chainC F i := by sorry
