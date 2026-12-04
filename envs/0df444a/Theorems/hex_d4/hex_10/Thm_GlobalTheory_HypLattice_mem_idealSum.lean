-- Prove2me | Theorems.hex_d4.hex_10.Thm_GlobalTheory_HypLattice_mem_idealSum
-- name    : GlobalTheory.HypLattice.mem_idealSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:27.858733+00:00
-- url     : https://prove2.me/theorems/d410c445-c3f4-56cf-b1db-9dc3d7b95b85
-- title:
--   Hyp Lattice: mem ideal Sum
-- statement:
--   The Hyp Lattice construction uses the mem ideal Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L61-L79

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

theorem GlobalTheory.HypLattice.mem_idealSum {v : Fin ρ → Y.V} {J : Fin ρ → FractionalIdeal (𝓞 E)⁰ E} {y : Y.V} :
    y ∈ idealSum Y v J ↔ ∃ β : Fin ρ → E, (∀ i, β i ∈ J i) ∧ y = ∑ i, β i • v i := by sorry
