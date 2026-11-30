-- Prove2me | Theorems.hex_7c.hex_fe.Thm_GlobalTheory_LocLanglands_TemperedRec_not_precedes_of_norm_eig
-- name    : GlobalTheory.LocLanglands.TemperedRec.not_precedes_of_norm_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:10.661304+00:00
-- url     : https://prove2.me/theorems/7cfee911-a49d-5313-8784-969b8fbbeebf
-- title:
--   Tempered Rec: not precedes of norm eig
-- statement:
--   The Tempered Rec construction uses the not precedes of norm eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedRepTemperedParameter.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedRepTemperedParameter.lean#L26-L26

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_57.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSumStatement
import Definitions.hex_2d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedSpecialOfUnitEigenStatement
import Definitions.hex_69.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNormStatement
import Definitions.hex_1c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharacterEigenProductStatement
import Definitions.hex_88.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumTemperedStatement
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocLanglands
open GlobalTheory.LocLanglands.TemperedRec

theorem GlobalTheory.LocLanglands.TemperedRec.not_precedes_of_norm_eig : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc → ∀ Δ Δ' : Segment (w.adicCompletion E), (∀ φ : Weil h, deg φ = 1 → ∀ α ∈ ((rc Δ.first).lpTw (((Δ.len : ℝ) - 1) / 2)).eig φ, ‖α‖ = 1) → (∀ φ : Weil h, deg φ = 1 → ∀ α ∈ ((rc Δ'.first).lpTw (((Δ'.len : ℝ) - 1) / 2)).eig φ, ‖α‖ = 1) → ¬ Δ.Precedes Δ' := by sorry
