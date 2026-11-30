-- Prove2me | Theorems.hex_ca.hex_31.Thm_GlobalTheory_ThetaLatImage_map_span_mem
-- name    : GlobalTheory.ThetaLatImage.map_span_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:32:03.784203+00:00
-- url     : https://prove2.me/theorems/ca31866b-e41c-592b-9172-00a81ed24d96
-- title:
--   Theta Lat Image: map span mem
-- statement:
--   The Theta Lat Image construction uses the map span mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeImageRationalHomLattice.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeImageRationalHomLattice.lean#L128-L137

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaLatImage
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}

theorem GlobalTheory.ThetaLatImage.map_span_mem {M M' : Type} [AddCommGroup M] [Module D.host.E M] [Module (𝓞 D.host.E) M]
    [IsScalarTower (𝓞 D.host.E) D.host.E M] [AddCommGroup M'] [Module D.host.E M']
    [Module (𝓞 D.host.E) M'] [IsScalarTower (𝓞 D.host.E) D.host.E M'] (f : M →ₗ[D.host.E] M')
    {S : Set M} {S' : Set M'} (h : ∀ x ∈ S, f x ∈ S') {x : M}
    (hx : x ∈ Submodule.span (𝓞 D.host.E) S) : f x ∈ Submodule.span (𝓞 D.host.E) S' := by sorry
