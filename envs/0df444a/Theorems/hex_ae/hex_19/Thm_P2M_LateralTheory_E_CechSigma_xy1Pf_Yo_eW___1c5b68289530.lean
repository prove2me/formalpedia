-- Prove2me | Theorems.hex_ae.hex_19.Thm_P2M_LateralTheory_E_CechSigma_xy1Pf_Yo_eW___1c5b68289530
-- name    : P2M_LateralTheory_E_CechSigma_xy1Pf_Yo_eW___1c5b68289530
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:19.734665+00:00
-- url     : https://prove2.me/theorems/ae197b78-1557-573a-9e46-4e9109e0faa8
-- title:
--   P2 M Lateral Theory E Cech Sigma xy1 Pf Yo e W   1c5b68289530: P2 M Lateral Theory E Cech Sigma xy1 Pf Yo e W   1c5b68289530
-- statement:
--   The P2 M Lateral Theory E Cech Sigma xy1 Pf Yo e W   1c5b68289530 construction uses the P2 M Lateral Theory E Cech Sigma xy1 Pf Yo e W   1c5b68289530 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechYoneda.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechYoneda.lean#L15-L20

import Definitions.hex_5a.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_CechSigmaOf
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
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
open LateralTheory LateralTheory.E LateralTheory.E.CechSigma_xy1Pf_Yo
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev

theorem P2M_LateralTheory_E_CechSigma_xy1Pf_Yo_eW___1c5b68289530 {A B : Scheme.{0}} (p : A ⟶ B) (n : ℕ) (i : Fin (n + 1)) :
    (eW p n).hom ≫ WidePullback.π _ i = yoneda.map (WidePullback.π _ i) := by sorry

alias «LateralTheory».«E».«CechSigma_xy1Pf_Yo».«eW_π» := P2M_LateralTheory_E_CechSigma_xy1Pf_Yo_eW___1c5b68289530
