-- Prove2me | Theorems.hex_5b.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_bnd_mono
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.bnd_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:25:56.50205+00:00
-- url     : https://prove2.me/theorems/5b0c6007-8c57-5816-9911-60e9c28a72fa
-- title:
--   Loc B: bnd mono
-- statement:
--   The Loc B construction uses the bnd mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L326-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L326-L331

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
variable (l K)
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.bnd_mono (d e : 𝓞 K) : (bnd d : Submodule (𝓞 K) (Fin n → K)) ≤ bnd (e * d) := by sorry
