-- Prove2me | Theorems.hex_c8.hex_6c.Thm_DifferentiableLines_FlagIso_exists_glue
-- name    : DifferentiableLines.FlagIso.exists_glue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:18.058871+00:00
-- url     : https://prove2.me/theorems/c86cde33-1f77-5a6a-bc34-efbf7e140c97
-- title:
--   Flag Iso: exists glue
-- statement:
--   The Flag Iso construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/IsIsoOfIntegral.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/IsIsoOfIntegral.lean#L81-L104

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso

theorem DifferentiableLines.FlagIso.exists_glue {X Z : Scheme.{0}}
    (R : ∀ (S : Type) [CommRing S] [IsLocalRing S], (Sp S ⟶ X) → (Sp S ⟶ Z) → Prop)
    (uniq : ∀ (S : Type) [CommRing S] [IsLocalRing S] t z z', R S t z → R S t z' → z = z')
    (loc : ∀ x : X, ∃ (U : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j) (a : U ⟶ Z), x ∈ Set.range j ∧
      ∀ (S : Type) [CommRing S] [IsLocalRing S] (t : Sp S ⟶ U), R S (t ≫ j) (t ≫ a)) :
    ∃ h : X ⟶ Z, ∀ (S : Type) [CommRing S] [IsLocalRing S] (t : Sp S ⟶ X), R S t (t ≫ h) := by sorry
