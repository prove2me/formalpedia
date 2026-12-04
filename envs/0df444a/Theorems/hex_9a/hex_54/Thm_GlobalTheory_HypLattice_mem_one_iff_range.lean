-- Prove2me | Theorems.hex_9a.hex_54.Thm_GlobalTheory_HypLattice_mem_one_iff_range
-- name    : GlobalTheory.HypLattice.mem_one_iff_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:15:53.240605+00:00
-- url     : https://prove2.me/theorems/9a54b117-1ed9-5bef-8957-d9aa2381d933
-- title:
--   Hyp Lattice: mem one iff range
-- statement:
--   The Hyp Lattice construction uses the mem one iff range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L22-L24

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
omit [NumberField E] [StarRing E]

theorem GlobalTheory.HypLattice.mem_one_iff_range {x : E} :
    x ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) ↔ x ∈ (algebraMap (𝓞 E) E).range := by sorry
