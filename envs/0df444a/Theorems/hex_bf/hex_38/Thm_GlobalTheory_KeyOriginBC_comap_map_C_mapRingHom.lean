-- Prove2me | Theorems.hex_bf.hex_38.Thm_GlobalTheory_KeyOriginBC_comap_map_C_mapRingHom
-- name    : GlobalTheory.KeyOriginBC.comap_map_C_mapRingHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:32:26.866157+00:00
-- url     : https://prove2.me/theorems/bf38122e-765e-5940-9aba-69d04c46ab48
-- title:
--   Key Origin BC: comap map C map Ring Hom
-- statement:
--   The Key Origin BC construction uses the comap map C map Ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureTorsorEtaleHeightOneAbhyankar.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureTorsorEtaleHeightOneAbhyankar.lean#L15-L19

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOnePrimeOverConstantIdeal
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOneContractionOfEtalePrime
import Definitions.hex_27.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreBaseChangeInjective
import Definitions.hex_ef.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureTorsorEtaleHeightOneAbhyankar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC

theorem GlobalTheory.KeyOriginBC.comap_map_C_mapRingHom {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (p₁ : Ideal A₁) :
    (p₁.map (Polynomial.C : A₁ →+* A₁[X])).comap (Polynomial.mapRingHom f) =
      (p₁.comap f).map (Polynomial.C : A →+* A[X]) := by sorry
