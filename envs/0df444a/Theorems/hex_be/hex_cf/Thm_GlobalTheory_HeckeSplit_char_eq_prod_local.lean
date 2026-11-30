-- Prove2me | Theorems.hex_be.hex_cf.Thm_GlobalTheory_HeckeSplit_char_eq_prod_local
-- name    : GlobalTheory.HeckeSplit.char_eq_prod_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:26:45.361096+00:00
-- url     : https://prove2.me/theorems/becf77b3-5cd2-443f-8ca4-298cc95e87d4
-- title:
--   Hecke Split: char eq prod local
-- statement:
--   The Hecke Split construction uses the char eq prod local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIdeleCharLocalFactorization.lean#L119-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIdeleCharLocalFactorization.lean#L119-L130

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_51.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
open Filter Topology
open GlobalTheory GlobalTheory.HeckeSplit
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.HeckeSplit.char_eq_prod_local (χ : Ideles L →* ℂˣ) (hχ : Continuous χ) (x : Ideles L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ v ∉ S, χ (localIdele L v (finPart L v x)) = 1) :
    χ x = χ (infIdele L (infPart L x)) * ∏ v ∈ S, χ (localIdele L v (finPart L v x)) := by sorry
