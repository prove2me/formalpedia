-- Prove2me | Theorems.hex_72.hex_a0.Thm_GlobalTheory_FinIsoGrp_exists_hom
-- name    : GlobalTheory.FinIsoGrp.exists_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:45:47.734852+00:00
-- url     : https://prove2.me/theorems/72a034da-1515-5206-b9ae-022fadf5e61b
-- title:
--   Fin Iso Grp: exists hom
-- statement:
--   The Fin Iso Grp construction uses the exists hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L75-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L75-L98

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

theorem GlobalTheory.FinIsoGrp.exists_hom [TopologicalSpace R] [IsTopologicalRing R] (σ : R →+* R) (p : R →+* R₁) (e : R) (he : e * e = e)
    (hσ : σ e = e) (a : Matrix m n R) (b : Matrix n m R)
    (hab : a * b = e • (1 : Matrix m m R)) (hba : b * a = e • (1 : Matrix n n R)) (hea : e • a = a) (hp : a.map p = 0)
    (J : Matrix n n R) (J' : Matrix m m R) (hJ : cT σ a * J' * a = e • J) :
    ∃ φ : kerU σ p J →* kerU σ p J', Continuous φ ∧
      ∀ g, ((φ g).1.1 : Matrix m m R) = 1 + a * ((g.1.1 : Matrix n n R) - 1) * b := by sorry
