-- Prove2me | Theorems.hex_98.hex_04.Thm_P2M_LateralTheory_E_CechSqPf_arrow__8fb119c7e905
-- name    : P2M_LateralTheory_E_CechSqPf_arrow__8fb119c7e905
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:22:11.178158+00:00
-- url     : https://prove2.me/theorems/980418b1-8569-5239-bf7e-a43fa1b08b00
-- title:
--   P2 M Lateral Theory E Cech Sq Pf arrow  8fb119c7e905: P2 M Lateral Theory E Cech Sq Pf arrow  8fb119c7e905
-- statement:
--   The P2 M Lateral Theory E Cech Sq Pf arrow  8fb119c7e905 construction uses the P2 M Lateral Theory E Cech Sq Pf arrow  8fb119c7e905 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralSurjectiveRingCechAugmentationEtaleEqv.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralSurjectiveRingCechAugmentationEtaleEqv.lean#L42-L44

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf

theorem P2M_LateralTheory_E_CechSqPf_arrow__8fb119c7e905 {C D : CommRingCat.{0}} (g : C ⟶ D) (n : SimplexCategory) (j : Fin (n.len + 1)) :
    g ≫ (WidePushout.ι (fun _ : Fin (n.len + 1) => g) j : D ⟶ (Arrow.mk g).cechConerve.obj n) = (coAug g).app n := by sorry

alias «LateralTheory».«E».«CechSqPf».«arrowι» := P2M_LateralTheory_E_CechSqPf_arrow__8fb119c7e905
