-- Prove2me | Theorems.hex_9d.hex_b2.Thm_P2M_LateralTheory_CohomologicalPurity_awMap_mk__713bcb0a7923
-- name    : P2M_LateralTheory_CohomologicalPurity_awMap_mk__713bcb0a7923
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:42:49.419154+00:00
-- url     : https://prove2.me/theorems/9db24d53-57d1-5f52-80e4-2a106b7bb1ec
-- title:
--   P2 M Lateral Theory Cohomological Purity aw Map mk  713bcb0a7923: P2 M Lateral Theory Cohomological Purity aw Map mk  713bcb0a7923
-- statement:
--   The P2 M Lateral Theory Cohomological Purity aw Map mk  713bcb0a7923 construction uses the P2 M Lateral Theory Cohomological Purity aw Map mk  713bcb0a7923 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L52-L56

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem P2M_LateralTheory_CohomologicalPurity_awMap_mk__713bcb0a7923 {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (g : R) (g' : S) (hg : ψ g = g') (x : R)
    (y : Submonoid.powers g) :
    awMap ψ g g' hg (IsLocalization.mk' _ x y) = IsLocalization.mk' (Localization.Away g') (ψ x)
      (⟨ψ y, by obtain ⟨n, hn⟩ := y.2; exact ⟨n, by rw [← hn, map_pow, hg]⟩⟩ : Submonoid.powers g') := by sorry

alias «LateralTheory».«CohomologicalPurity».«awMap_mk'» := P2M_LateralTheory_CohomologicalPurity_awMap_mk__713bcb0a7923
