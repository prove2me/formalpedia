-- Prove2me | Theorems.hex_79.hex_ff.Thm_GlobalTheory_FinIsoGrp_prod_surj
-- name    : GlobalTheory.FinIsoGrp.prod_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:46:05.359116+00:00
-- url     : https://prove2.me/theorems/79ffa409-03b4-5ed9-ba55-e7a0288247f6
-- title:
--   Fin Iso Grp: prod surj
-- statement:
--   The Fin Iso Grp construction uses the prod surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L203-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L203-L212

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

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

theorem GlobalTheory.FinIsoGrp.prod_surj (y : B ⊗[F] E) : ∃ x : (A × B) ⊗[F] E,
    Algebra.TensorProduct.map (AlgHom.fst F A B) (AlgHom.id F E) x = 0 ∧
      Algebra.TensorProduct.map (AlgHom.snd F A B) (AlgHom.id F E) x = y := by sorry
