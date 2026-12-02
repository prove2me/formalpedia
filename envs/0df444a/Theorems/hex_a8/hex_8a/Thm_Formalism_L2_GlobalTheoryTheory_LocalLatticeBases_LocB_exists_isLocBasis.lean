-- Prove2me | Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:00:23.143738+00:00
-- url     : https://prove2.me/theorems/a88adc2a-b744-4747-a110-3922acbb4d34
-- title:
--   Loc B: exists is Loc Basis
-- statement:
--   The Loc B construction uses the exists is Loc Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L248-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L248-L289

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
variable {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (A : Submodule (𝓞 K) (Fin n → K)) (hfg : A.FG)
    (hsp : Submodule.span K (A : Set (Fin n → K)) = ⊤) :
    ∃ B : GL (Fin n) K, Formalism.L2.Forms.IsLocBasis l (A : Set (Fin n → K)) B := by sorry
