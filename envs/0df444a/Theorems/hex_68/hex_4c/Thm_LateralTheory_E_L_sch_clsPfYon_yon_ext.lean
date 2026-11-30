-- Prove2me | Theorems.hex_68.hex_4c.Thm_LateralTheory_E_L_sch_clsPfYon_yon_ext
-- name    : LateralTheory.E.L_sch_clsPfYon.yon_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:40.843241+00:00
-- url     : https://prove2.me/theorems/684cc8e4-6890-5b2a-b67b-27261d5abe91
-- title:
--   L sch cls Pf Yon: yon ext
-- statement:
--   The L sch cls Pf Yon construction uses the yon ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSchClsPfYon.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSchClsPfYon.lean#L34-L48

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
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
open LateralTheory LateralTheory.E LateralTheory.E.L_sch_clsPfYon
variable (R : Type) [CommRing R]

theorem LateralTheory.E.L_sch_clsPfYon.yon_ext {G : Shv R} {X : Scheme.{0}} (φ ψ : (free R).obj (yoneda.obj X) ⟶ G)
    (h : Sec.map φ (freeGen R _ X (𝟙 X)) = Sec.map ψ (freeGen R _ X (𝟙 X))) : φ = ψ := by sorry
