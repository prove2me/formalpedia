-- Prove2me | Theorems.hex_7e.hex_3e.Thm_GlobalTheory_FinIsoGrp_comm_sig
-- name    : GlobalTheory.FinIsoGrp.comm_sig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:45:57.896408+00:00
-- url     : https://prove2.me/theorems/7e3e54f2-74e5-580c-bf8f-f6698d8f07e9
-- title:
--   Fin Iso Grp: comm sig
-- statement:
--   The Fin Iso Grp construction uses the comm sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L222-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L222-L228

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

theorem GlobalTheory.FinIsoGrp.comm_sig (σ : E →ₐ[F] E) (x : A ⊗[F] E) :
    Algebra.TensorProduct.comm F A E (Algebra.TensorProduct.map (AlgHom.id F A) σ x) =
      Algebra.TensorProduct.map σ (AlgHom.id F A) (Algebra.TensorProduct.comm F A E x) := by sorry
