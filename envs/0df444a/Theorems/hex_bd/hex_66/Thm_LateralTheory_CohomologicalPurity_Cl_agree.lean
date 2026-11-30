-- Prove2me | Theorems.hex_bd.hex_66.Thm_LateralTheory_CohomologicalPurity_Cl_agree
-- name    : LateralTheory.CohomologicalPurity.Cl.agree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:22.704744+00:00
-- url     : https://prove2.me/theorems/bd66ba38-473c-5efe-b185-19c67c78e955
-- title:
--   Cl: agree
-- statement:
--   The Cl construction uses the agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L174-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L174-L189

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
variable {d q : ℕ}

theorem LateralTheory.CohomologicalPurity.Cl.agree [NeZero q] (hT : IsThom d (thom d)) (hC : LeafCmp) {P : SP d} (hq : IsUnit (q : Γ(P.X, ⊤))) (F F₀ : Frame P)
    (h₀ : IsOpenImmersion F₀.w) (y) (hy : F.w y ∈ Set.range F₀.w) :
    ∃ (t : Pc (off F.B F.I)) (u : t.Y ⟶ Spec (CommRingCat.of F₀.B)) (h : t.V ≤ u ⁻¹ᵁ off F₀.B F₀.I),
      t.j ≫ F.w = u ≫ F₀.w ∧ y ∈ Set.range t.j ∧
      t.res q _ _ (F.th q) = Hs.pull q (opnMap u t.V _ h) _ _ (F₀.th q) := by sorry
