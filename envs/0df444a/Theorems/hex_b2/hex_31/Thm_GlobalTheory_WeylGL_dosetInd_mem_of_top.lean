-- Prove2me | Theorems.hex_b2.hex_31.Thm_GlobalTheory_WeylGL_dosetInd_mem_of_top
-- name    : GlobalTheory.WeylGL.dosetInd_mem_of_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:35:55.692381+00:00
-- url     : https://prove2.me/theorems/b2312a90-ac26-5ea2-9661-11ec4da386c2
-- title:
--   Weyl GL: doset Ind mem of top
-- statement:
--   The Weyl GL construction uses the doset Ind mem of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L93-L101

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.WeylGL.dosetInd_mem_of_top (A : Submodule ℂ (G → ℂ)) {f : G → ℂ} (hf : f ∈ Hecke ℂ K) (hA : f ∈ A) {s : G} (h0 : f s ≠ 0)
    (hs : ∀ g, f g ≠ 0 → (∃ a ∈ K, ∃ b ∈ K, g = a * s * b) ∨ dosetInd ℂ K g ∈ A) : dosetInd ℂ K s ∈ A := by sorry
