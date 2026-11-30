-- Prove2me | Theorems.hex_54.hex_93.Thm_LateralTheory_CohomologicalPurity_DictPf_clD_surj
-- name    : LateralTheory.CohomologicalPurity.DictPf.clD_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:27.433129+00:00
-- url     : https://prove2.me/theorems/5493cb60-1e27-4c1c-96f5-7c6e264cddf4
-- title:
--   Dict Pf: cl D surj
-- statement:
--   The Dict Pf construction uses the cl D surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L101-L103

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)

theorem LateralTheory.CohomologicalPurity.DictPf.clD_surj (P : PSh) (x : CohomologyClass ((chains (ZMod q)).obj (disc.obj P)) (KK q i) n) :
    ∃ a, a ≫ (KK q i).d n (n + 1) = 0 ∧ clD hD q n i P a = x := by sorry
