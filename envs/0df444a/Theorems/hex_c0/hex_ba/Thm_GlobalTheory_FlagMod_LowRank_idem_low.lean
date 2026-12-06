-- Prove2me | Theorems.hex_c0.hex_ba.Thm_GlobalTheory_FlagMod_LowRank_idem_low
-- name    : GlobalTheory.FlagMod.LowRank.idem_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:13:50.956193+00:00
-- url     : https://prove2.me/theorems/c0ba444e-1a0b-5cab-9415-6003de9b0120
-- title:
--   Low Rank: idem low
-- statement:
--   The Low Rank construction uses the idem low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsFlagModelField.lean#L18-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsFlagModelField.lean#L18-L57

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)

theorem GlobalTheory.FlagMod.LowRank.idem_low {R L : Type} [CommRing R] [Field L] (φ : R →+* L) (hφ : Function.Injective φ) {n m : ℕ} (hm : m ≤ 1)
    (e : Matrix (Fin n) (Fin n) R) (he : e * e = e) (N : Submodule L (Fin n → L))
    (hN : ∀ v, v ∈ N ↔ (e.map φ).mulVec v = v) (hr : Module.finrank L N = m) :
    (∑ ix : Fin m → Fin n, ∏ i, e (ix i) (ix i) = 1) ∧
      ∀ ix : Fin m → Fin n, (∏ i, e (ix i) (ix i)) • e = e.submatrix id ix * e.submatrix ix id := by sorry
