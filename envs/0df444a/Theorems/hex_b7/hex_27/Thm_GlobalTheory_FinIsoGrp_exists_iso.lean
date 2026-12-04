-- Prove2me | Theorems.hex_b7.hex_27.Thm_GlobalTheory_FinIsoGrp_exists_iso
-- name    : GlobalTheory.FinIsoGrp.exists_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:45:58.142565+00:00
-- url     : https://prove2.me/theorems/b727bb42-c2c6-5385-a079-d06e0e2ed926
-- title:
--   Fin Iso Grp: exists iso
-- statement:
--   The Fin Iso Grp construction uses the exists iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L100-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L100-L181

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinIsoGrp
open Formalism.UG
variable {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂]
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem GlobalTheory.FinIsoGrp.exists_iso [TopologicalSpace R] [IsTopologicalRing R] (σ : R →+* R) (σ₂ : R₂ →+* R₂) (p : R →+* R₁) (q : R →+* R₂)
    (hinj : ∀ x y, p x = p y → q x = q y → x = y) (hsurj : ∀ y, ∃ x, p x = 0 ∧ q x = y)
    (hp : ∀ x, p x = 0 → p (σ x) = 0) (hq : ∀ x, q (σ x) = σ₂ (q x))
    (J : Matrix n n R) (J' : Matrix m m R) (j : Matrix m n R₂) (j' : Matrix n m R₂) (h1 : j * j' = 1) (h2 : j' * j = 1)
    (hJ : cT σ₂ j * J'.map q * j = J.map q) :
    ∃ Φ : kerU σ p J ≃ₜ* kerU σ p J', ∀ g,
      ((Φ g).1.1 : Matrix m m R).map q * j = j * (g.1.1 : Matrix n n R).map q := by sorry
