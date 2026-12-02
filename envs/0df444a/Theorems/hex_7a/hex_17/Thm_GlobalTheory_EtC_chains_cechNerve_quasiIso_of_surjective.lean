-- Prove2me | Theorems.hex_7a.hex_17.Thm_GlobalTheory_EtC_chains_cechNerve_quasiIso_of_surjective
-- name    : GlobalTheory.EtC.chains_cechNerve_quasiIso_of_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:49.036027+00:00
-- url     : https://prove2.me/theorems/7a17f730-dced-58e0-b624-c864189a22b4
-- title:
--   Et C: chains cech Nerve quasi Iso of surjective
-- statement:
--   The Et C construction uses the chains cech Nerve quasi Iso of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSurjective.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSurjective.lean#L118-L123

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
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.chains_cechNerve_quasiIso_of_surjective : ∀ (R : Type) [CommRing R] {P Q : PSh} (φ : P ⟶ Q),
    (∀ U, Function.Surjective (φ.app U)) →
      QuasiIso ((chains R).map (show (Arrow.mk φ).cechNerve ⟶ disc.obj Q from
        (Arrow.mk φ).augmentedCechNerve.hom)) := by sorry
