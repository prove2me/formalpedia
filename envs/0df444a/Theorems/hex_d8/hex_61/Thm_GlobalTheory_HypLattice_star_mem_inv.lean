-- Prove2me | Theorems.hex_d8.hex_61.Thm_GlobalTheory_HypLattice_star_mem_inv
-- name    : GlobalTheory.HypLattice.star_mem_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:31.391208+00:00
-- url     : https://prove2.me/theorems/d861177a-54a7-5072-88f6-d51dd18b2b45
-- title:
--   Hyp Lattice: star mem inv
-- statement:
--   The Hyp Lattice construction uses the star mem inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L42-L49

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

theorem GlobalTheory.HypLattice.star_mem_inv {I : FractionalIdeal (𝓞 E)⁰ E} (h0 : I ≠ 0) (hI : ∀ x ∈ I, star x ∈ I) :
    ∀ x ∈ I⁻¹, star x ∈ I⁻¹ := by sorry
