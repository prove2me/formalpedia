-- Prove2me | Theorems.hex_cc.hex_da.Thm_LateralTheory_E_ChasePf_psi_hom_snd
-- name    : LateralTheory.E.ChasePf.psi_hom_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:52:07.807224+00:00
-- url     : https://prove2.me/theorems/ccda7050-cd4f-5bab-b003-7de5bfc3c6cc
-- title:
--   Chase Pf: psi hom snd
-- statement:
--   The Chase Pf construction uses the psi hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L28-L30

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf

theorem LateralTheory.E.ChasePf.psi_hom_snd {Z : Scheme.{0}} (A B C : Z.Opens) (hC : C = A ⊓ B) :
    (psi A B C hC).hom ≫ C.ι = pullback.snd A.ι B.ι ≫ B.ι := by sorry
