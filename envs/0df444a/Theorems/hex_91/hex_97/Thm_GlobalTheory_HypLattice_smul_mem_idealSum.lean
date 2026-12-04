-- Prove2me | Theorems.hex_91.hex_97.Thm_GlobalTheory_HypLattice_smul_mem_idealSum
-- name    : GlobalTheory.HypLattice.smul_mem_idealSum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:23:22.364617+00:00
-- url     : https://prove2.me/theorems/9197bf30-a27d-583e-ba7d-7039896c2875
-- title:
--   Hyp Lattice: smul mem ideal Sum
-- statement:
--   The Hyp Lattice construction uses the smul mem ideal Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L57-L59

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
variable {Y : HSpace E} {ρ : ℕ}

theorem GlobalTheory.HypLattice.smul_mem_idealSum (v : Fin ρ → Y.V) {J : Fin ρ → FractionalIdeal (𝓞 E)⁰ E} (i : Fin ρ) {a : E}
    (ha : a ∈ J i) : a • v i ∈ idealSum Y v J := by sorry
