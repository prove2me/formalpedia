-- Prove2me | Theorems.hex_92.hex_88.Thm_GlobalTheory_HypLattice_star_mem_pow
-- name    : GlobalTheory.HypLattice.star_mem_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:28.128964+00:00
-- url     : https://prove2.me/theorems/92885d85-3dfa-5f76-b6d7-b31c78c244ea
-- title:
--   Hyp Lattice: star mem pow
-- statement:
--   The Hyp Lattice construction uses the star mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L26-L40

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.HypLattice.star_mem_pow {I : FractionalIdeal (𝓞 E)⁰ E} (hI : ∀ x ∈ I, star x ∈ I) (n : ℕ) :
    ∀ x ∈ I ^ n, star x ∈ I ^ n := by sorry
