-- Prove2me | Theorems.hex_b5.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_mem_range_rl_iff
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_range_rl_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:27:38.55699+00:00
-- url     : https://prove2.me/theorems/b596a751-9e30-5164-83db-102bf710d2c6
-- title:
--   Loc B: mem range rl iff
-- statement:
--   The Loc B construction uses the mem range rl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L84-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L84-L120

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_range_rl_iff (y : K) :
    y ∈ (algebraMap (Rl l K) K).range ↔ ∃ s : ℕ, ¬ l ∣ s ∧ (s : K) * y ∈ (algebraMap (𝓞 K) K).range := by sorry
