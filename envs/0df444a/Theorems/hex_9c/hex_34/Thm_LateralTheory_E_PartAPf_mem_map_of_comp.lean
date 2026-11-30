-- Prove2me | Theorems.hex_9c.hex_34.Thm_LateralTheory_E_PartAPf_mem_map_of_comp
-- name    : LateralTheory.E.PartAPf.mem_map_of_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:08.038677+00:00
-- url     : https://prove2.me/theorems/9c34bce8-bc3a-535e-a567-98d76f9db8f0
-- title:
--   Part APf: mem map of comp
-- statement:
--   The Part APf construction uses the mem map of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartAPf.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartAPf.lean#L13-L29

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_67.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_PartAPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.PartAPf
variable {B : Type} [CommRing B]

theorem LateralTheory.E.PartAPf.mem_map_of_comp (I : Ideal B) (P : PartDiagCut.Part (B ⧸ I)) (z : PiLocalization₂ I P)
    (hz : ∀ e : P.1, z e ∈ I.map (algebraMap B (Localization (S I e.1)))) : z ∈ I.map (βP I P) := by sorry
