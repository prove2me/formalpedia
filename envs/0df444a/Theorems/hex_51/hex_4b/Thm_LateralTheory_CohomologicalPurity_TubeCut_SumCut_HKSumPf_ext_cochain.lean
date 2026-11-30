-- Prove2me | Theorems.hex_51.hex_4b.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_HKSumPf_ext_cochain
-- name    : LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.ext_cochain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:45.259128+00:00
-- url     : https://prove2.me/theorems/514bb9ab-38eb-57c6-8edb-83762416918d
-- title:
--   HKSum Pf: ext cochain
-- statement:
--   The HKSum Pf construction uses the ext cochain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSumPf.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSumPf.lean#L36-L43

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b6.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
variable {R : Type} [CommRing R] {A : Type} {K : A → Cx R} {c : Cofan K}
variable {L : Cx R} {n : ℤ}

theorem LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.ext_cochain (hc : IsColimit c) {z₁ z₂ : Cochain c.pt L n}
    (h : ∀ a, (Cochain.ofHom (c.inj a)).comp z₁ (zero_add n) = (Cochain.ofHom (c.inj a)).comp z₂ (zero_add n)) :
    z₁ = z₂ := by sorry
