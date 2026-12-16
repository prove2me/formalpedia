-- Prove2me | Theorems.hex_7e.hex_c4.Thm_GlobalTheory_JR_OrbLC_part4
-- name    : GlobalTheory.JR.OrbLC.part4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:07:27.42042+00:00
-- url     : https://prove2.me/theorems/7ec4f0ac-d7c8-5227-96ab-956d5cee8ce2
-- title:
--   Orb LC: part4
-- statement:
--   The Orb LC construction uses the part4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisOrbitalIntegralsInvariantLocallyCon.lean#L181-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisOrbitalIntegralsInvariantLocallyCon.lean#L181-L216

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_65.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitInvariantMapProperStatement
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActionHermitianInvariantsTransitiveStatement
import Definitions.hex_0d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantImageOpenClosedLocalSectionsStatement
import Definitions.hex_51.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisTransferFactorKrylovDetStatement
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodulaStatement
import Definitions.hex_af.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeneralLinearHaarIsMulRightInvariantUnramifiedStatement
import Definitions.hex_59.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegralsInvariantLocallyCon
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_58.hex_36.Thm_GlobalTheory_JR_HermInv_part4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.OrbLC

theorem GlobalTheory.JR.OrbLC.part4 (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
    [Unram F E] (r : ℕ) (M : Meas r F E) (f : Hn r F E → ℂ) (hf : IsTest f) (a₀ : Inv r F) (X₀ : Hn r F E)
    (hΔ : Delta a₀ ≠ 0) (hX₀ : HasInv X₀ a₀) :
    ∀ᶠ a in 𝓝 a₀, (∃ X : Hn r F E, HasInv X a) ∧ ∀ X : Hn r F E, HasInv X a → orbU M f X = orbU M f X₀ := by sorry
