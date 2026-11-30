-- Prove2me | Theorems.hex_57.hex_94.Thm_LateralTheory_KummerTheory_NrmMkPf_aux
-- name    : LateralTheory.KummerTheory.NrmMkPf.aux
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:23.99878+00:00
-- url     : https://prove2.me/theorems/579412dd-894a-525f-b136-fa9041611dba
-- title:
--   Nrm Mk Pf: aux
-- statement:
--   The Nrm Mk Pf construction uses the aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NrmMkPf.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NrmMkPf.lean#L38-L42

import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
import Definitions.hex_d1.hex_f8.Def_Development_EtaleCohomology_KummerTheory_NrmMkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.NrmMkPf

theorem LateralTheory.KummerTheory.NrmMkPf.aux (R : Type) [CommRing R] {E : Spc} {I : Cx R} (n j : ℤ)
    (φ : ∀ p : ℕ, -(p : ℤ) + n = j → ((free R).obj (E.obj (op (SimplexCategory.mk p))) ⟶ I.X j)) (p q : ℕ) (hpq : q = p)
    (hi : -(p : ℤ) = -(q : ℤ)) (hp : -(p : ℤ) + n = j) (hq : -(q : ℤ) + n = j) :
    (((chains R).obj E).XIsoOfEq hi).hom ≫ (chainsXIso R E q).hom ≫ φ q hq = (chainsXIso R E p).hom ≫ φ p hp := by sorry
