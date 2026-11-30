-- Prove2me | Theorems.hex_73.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Flat_stalkMap_comp_surjective_of_open_part
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.stalkMap_comp_surjective_of_open_part
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:56:20.628189+00:00
-- url     : https://prove2.me/theorems/735915f5-f36b-4931-8e1c-529869d7a434
-- title:
--   Flat: stalk Map comp surjective of open part
-- statement:
--   The Flat construction uses the stalk Map comp surjective of open part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSurjectiveOpenImmersion.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSurjectiveOpenImmersion.lean#L7-L28

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f5.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSurjectiveOpenImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.stalkMap_comp_surjective_of_open_part :
    ∀ (S X₀ Xg X' : Scheme.{0}) (e : Xg ⟶ X₀) (f : X' ⟶ Xg) (W' : X'.Opens)
      (jW : W'.toScheme ⟶ S) (jQ : S ⟶ Xg), IsPreimmersion e → IsOpenImmersion jQ → IsIso jW →
      jW ≫ jQ = W'.ι ≫ f → ∀ x ∈ W', Function.Surjective ((f ≫ e).stalkMap x).hom := by sorry
