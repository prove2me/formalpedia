-- Prove2me | Theorems.hex_b1.hex_85.Thm_GlobalTheory_EtC_CechSplit_free_sections_quasiIso
-- name    : GlobalTheory.EtC.CechSplit.free_sections_quasiIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:54.955822+00:00
-- url     : https://prove2.me/theorems/b185c897-825f-508f-8027-5c9fb78f9ada
-- title:
--   Cech Split: free sections quasi Iso
-- statement:
--   The Cech Split construction uses the free sections quasi Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSurjective.lean#L81-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSurjective.lean#L81-L112

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsQuasiIsoOfSections
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open Simplicial SimplicialObject.Augmented
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CechSplit
variable {P Q : PSh} (φ : P ⟶ Q) (hφ : ∀ U, Function.Surjective (φ.app U)) (U : Scheme.{0})
include hφ

theorem GlobalTheory.EtC.CechSplit.free_sections_quasiIso (R : Type) [CommRing R] :
    QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{1} (ULift.{1} R))).map
      (((SimplicialObject.whiskering _ _).obj ((evaluation _ _).obj (op U) ⋙ uliftFunctor.{1} ⋙
        ModuleCat.free (ULift.{1} R))).map
          (show (Arrow.mk φ).cechNerve ⟶ disc.obj Q from (Arrow.mk φ).augmentedCechNerve.hom))) := by sorry
