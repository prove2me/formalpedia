-- Prove2me | Theorems.hex_c3.hex_a4.Thm_GlobalTheory_GeoTie_ReadExt_norm_eq_zpow
-- name    : GlobalTheory.GeoTie.ReadExt.norm_eq_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:50:32.043899+00:00
-- url     : https://prove2.me/theorems/c3a49f3a-00e9-5dd0-9e66-88494c4a1942
-- title:
--   Read Ext: norm eq zpow
-- statement:
--   The Read Ext construction uses the norm eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L81-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L81-L112

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_ac.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegral
import Definitions.hex_17.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCDVRFractionFieldReadingInCpFiniteExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.GeoTie GlobalTheory.GoodPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoTie GlobalTheory.GeoTie.ReadExt

theorem GlobalTheory.GeoTie.ReadExt.norm_eq_zpow (T : CDVR) {C : Type} [NormedField C] (k : T.Fr →+* C)
    (hball : ∀ x, ‖k x‖ ≤ 1 ↔ InV T x) {π : T.V} (hπ : Irreducible π) (x : T.Fr) (hx : x ≠ 0) :
    ‖k x‖ = ‖k (algebraMap T.V T.Fr π)‖ ^ vV T.V x := by sorry
