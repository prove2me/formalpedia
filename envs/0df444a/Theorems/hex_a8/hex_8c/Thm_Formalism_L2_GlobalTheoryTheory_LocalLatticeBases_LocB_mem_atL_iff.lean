-- Prove2me | Theorems.hex_a8.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_mem_atL_iff
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_atL_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:22:51.525857+00:00
-- url     : https://prove2.me/theorems/a88c6efc-a5e8-52eb-99d1-3c6be27b49ca
-- title:
--   Loc B: mem at L iff
-- statement:
--   The Loc B construction uses the mem at L iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L152-L154

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_47.hex_9a.Thm_UpperTheory_Reformulated_B_StandardLattice_mem_atL_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
variable (V : Type) [AddCommGroup V] [Module K V]
attribute [local instance] rlModule
variable {V} [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_atL_iff {L : Submodule (𝓞 K) V} {x : V} :
    x ∈ atL l K L ↔ ∃ s ∈ Ml l K, s • x ∈ L := by sorry
