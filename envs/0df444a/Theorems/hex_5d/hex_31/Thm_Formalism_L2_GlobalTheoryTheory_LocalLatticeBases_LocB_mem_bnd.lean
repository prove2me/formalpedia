-- Prove2me | Theorems.hex_5d.hex_31.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_mem_bnd
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_bnd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:48:30.314666+00:00
-- url     : https://prove2.me/theorems/5d31120a-416a-4c0f-b993-6373900d571f
-- title:
--   Loc B: mem bnd
-- statement:
--   The Loc B construction uses the mem bnd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L301-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L301-L306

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
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_bnd (d : 𝓞 K) (x : Fin n → K) :
    x ∈ bnd d ↔ ∀ a, algebraMap (𝓞 K) K d * x a ∈ (algebraMap (𝓞 K) K).range := by sorry
