-- Prove2me | Theorems.hex_b3.hex_d6.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_shortExact_cok
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.shortExact_cok
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:33:01.275577+00:00
-- url     : https://prove2.me/theorems/b3d63c7e-7340-4f53-b517-bf696af65ff1
-- title:
--   Exc Sp: short Exact cok
-- statement:
--   The Exc Sp construction uses the short Exact cok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafConeCokPf.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafConeCokPf.lean#L27-L30

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Definitions.hex_9f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafConeCokPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.shortExact_cok {R : Type} [CommRing R] {K L : Cx R} (f : K ⟶ L) (hf : ∀ n, Mono (f.f n)) :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact := by sorry
