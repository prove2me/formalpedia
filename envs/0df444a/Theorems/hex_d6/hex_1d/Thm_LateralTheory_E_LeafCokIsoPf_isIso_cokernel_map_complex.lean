-- Prove2me | Theorems.hex_d6.hex_1d.Thm_LateralTheory_E_LeafCokIsoPf_isIso_cokernel_map_complex
-- name    : LateralTheory.E.LeafCokIsoPf.isIso_cokernel_map_complex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:34.924142+00:00
-- url     : https://prove2.me/theorems/d61dcf2c-e3a6-5ccf-a1d0-b51d76e67223
-- title:
--   Leaf Cok Iso Pf: is Iso cokernel map complex
-- statement:
--   The Leaf Cok Iso Pf construction uses the is Iso cokernel map complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCokIsoPf.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCokIsoPf.lean#L23-L42

import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Definitions.hex_7e.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_LeafCokIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LeafCokIsoPf

theorem LateralTheory.E.LeafCokIsoPf.isIso_cokernel_map_complex {C : Type*} [Category C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
    {K' L' K L : HomologicalComplex C c}
    (a : K' ⟶ L') (u : K' ⟶ K) (v : L' ⟶ L) (b : K ⟶ L) (w : a ≫ v = u ≫ b)
    (hpo : ∀ n, IsPushout (a.f n) (u.f n) (v.f n) (b.f n)) :
    IsIso (cokernel.map a b u v w) := by sorry
