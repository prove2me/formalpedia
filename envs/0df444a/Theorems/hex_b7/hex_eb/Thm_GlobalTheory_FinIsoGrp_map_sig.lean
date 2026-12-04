-- Prove2me | Theorems.hex_b7.hex_eb.Thm_GlobalTheory_FinIsoGrp_map_sig
-- name    : GlobalTheory.FinIsoGrp.map_sig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:21:12.242158+00:00
-- url     : https://prove2.me/theorems/b7eb10a9-b69c-53ca-bbd3-6898f455b3af
-- title:
--   Fin Iso Grp: map sig
-- statement:
--   The Fin Iso Grp construction uses the map sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L214-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L214-L220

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
open scoped TensorProduct
variable {F E A B : Type} [Field F] [CommRing E] [Algebra F E] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

theorem GlobalTheory.FinIsoGrp.map_sig (f : A →ₐ[F] B) (σ : E →ₐ[F] E) (x : A ⊗[F] E) :
    Algebra.TensorProduct.map f (AlgHom.id F E) (Algebra.TensorProduct.map (AlgHom.id F A) σ x) =
      Algebra.TensorProduct.map (AlgHom.id F B) σ (Algebra.TensorProduct.map f (AlgHom.id F E) x) := by sorry
