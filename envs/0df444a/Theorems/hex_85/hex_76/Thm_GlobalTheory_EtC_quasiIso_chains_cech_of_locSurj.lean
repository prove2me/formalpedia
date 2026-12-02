-- Prove2me | Theorems.hex_85.hex_76.Thm_GlobalTheory_EtC_quasiIso_chains_cech_of_locSurj
-- name    : GlobalTheory.EtC.quasiIso_chains_cech_of_locSurj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:38:40.776454+00:00
-- url     : https://prove2.me/theorems/85762a24-de8a-55ab-8bf5-1c4bfface647
-- title:
--   Et C: quasi Iso chains cech of loc Surj
-- statement:
--   The Et C construction uses the quasi Iso chains cech of loc Surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoCechNerveChainsOfEtaleLocallySurjective.lean#L60-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoCechNerveChainsOfEtaleLocallySurjective.lean#L60-L100

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSurjectiveStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafMapMonoEpiIsoStatement
import Definitions.hex_0f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIso
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoCechNerveChainsOfEtaleLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.quasiIso_chains_cech_of_locSurj (R : Type) [CommRing R] {P Q : PSh} (φ : P ⟶ Q)
    (hφ : ∀ U (y : Q.obj (op U)), Loc U fun V g => ∃ x, φ.app (op V) x = Q.map g.op y) :
    QuasiIso ((chains R).map (show (Arrow.mk φ).cechNerve ⟶ disc.obj Q from
      (Arrow.mk φ).augmentedCechNerve.hom)) := by sorry
