-- Prove2me | Theorems.hex_7f.hex_98.Thm_LateralTheory_KummerTheory_HomKillPf_cover_mem
-- name    : LateralTheory.KummerTheory.HomKillPf.cover_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:22.860186+00:00
-- url     : https://prove2.me/theorems/7f987f85-b84a-5aef-a825-6bd59a800dd3
-- title:
--   Hom Kill Pf: cover mem
-- statement:
--   The Hom Kill Pf construction uses the cover mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L9-L15

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_40.hex_0d.Def_Development_EtaleCohomology_KummerTheory_HomKillPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.HomKillPf
open LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.HomKillPf.cover_mem {S : Scheme.{0}} {U : Over S} (V : U.left → Over S) (g : ∀ u, V u ⟶ U)
    (hg : ∀ u, Nbhd (g u) u) : Sieve.ofArrows V g ∈ (Scheme.etaleTopology.over S) U := by sorry
