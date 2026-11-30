-- Prove2me | Theorems.hex_c4.hex_6a.Thm_GlobalTheory_PlaceProj_hom_eq_of_ker
-- name    : GlobalTheory.PlaceProj.hom_eq_of_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:16:08.558994+00:00
-- url     : https://prove2.me/theorems/c46a5817-a81b-5fc9-b97f-d44d05ccbdef
-- title:
--   Place Proj: hom eq of ker
-- statement:
--   The Place Proj construction uses the hom eq of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L248-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L248-L275

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj

theorem GlobalTheory.PlaceProj.hom_eq_of_ker {O k ι : Type} [CommRing O] [CommRing k] [IsDomain k] [Finite ι] (l : ℕ) (hl : l.Prime)
    [CharP k l] (e : ι → O →+* k) (he : Function.Injective e) (i0 : ι)
    (hq : ∀ x, e i0 x ^ l ^ Nat.card ι = e i0 x) (hk : ∀ i x, e i0 x = 0 → e i x = 0)
    (ψ : O →+* k) (hψ : ∀ x, e i0 x = 0 → ψ x = 0) : ∃ i, ψ = e i := by sorry
