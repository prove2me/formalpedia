-- Prove2me | Theorems.hex_6a.hex_ac.Thm_P2M_LateralTheory_CohomologicalPurity_pull_sq__7f6f3887aeac
-- name    : P2M_LateralTheory_CohomologicalPurity_pull_sq__7f6f3887aeac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:11.929695+00:00
-- url     : https://prove2.me/theorems/6aac975a-4a4f-5bae-b481-afdbad818b80
-- title:
--   P2 M Lateral Theory Cohomological Purity pull sq  7f6f3887aeac: P2 M Lateral Theory Cohomological Purity pull sq  7f6f3887aeac
-- statement:
--   The P2 M Lateral Theory Cohomological Purity pull sq  7f6f3887aeac construction uses the P2 M Lateral Theory Cohomological Purity pull sq  7f6f3887aeac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L177-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L177-L184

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

theorem P2M_LateralTheory_CohomologicalPurity_pull_sq__7f6f3887aeac (q : ℕ) (n i : ℤ) {R S : CommRingCat.{0}} (ψ : R ⟶ S) (g : R) (g' : S) (hg : ψ.hom g = g')
    (U : (Spec R).Opens) (hU : U = PrimeSpectrum.basicOpen g)
    (U' : (Spec S).Opens) (hU' : U' = PrimeSpectrum.basicOpen g')
    (h : U' ≤ Spec.map ψ ⁻¹ᵁ U) (y : Ht q (sch.obj (Spec (CommRingCat.of (Localization.Away g)))) n i) :
    pull _ (opnMap (Spec.map ψ) U' U h).left (tw q i) n (pull _ (sch.map (opIso g U hU).hom) _ _ y) =
      pull _ (sch.map (opIso g' U' hU').hom) _ _ (pull _ (sch.map (Spec.map (CommRingCat.ofHom (awMap ψ.hom g g' hg))))
        _ _ y) := by sorry

alias «LateralTheory».«CohomologicalPurity».«pull_sq'» := P2M_LateralTheory_CohomologicalPurity_pull_sq__7f6f3887aeac
