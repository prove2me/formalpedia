-- Prove2me | Theorems.hex_a7.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_natCast_mem_Ml
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.natCast_mem_Ml
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:48:55.910948+00:00
-- url     : https://prove2.me/theorems/a7efbbfc-f2af-5c88-b7ad-4997704c183b
-- title:
--   Loc B: nat Cast mem Ml
-- statement:
--   The Loc B construction uses the nat Cast mem Ml property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L43-L44

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.natCast_mem_Ml {s : ℕ} (hs : ¬ l ∣ s) : (s : 𝓞 K) ∈ Ml l K := by sorry
