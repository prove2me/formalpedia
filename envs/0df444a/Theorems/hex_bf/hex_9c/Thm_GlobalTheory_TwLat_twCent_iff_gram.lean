-- Prove2me | Theorems.hex_bf.hex_9c.Thm_GlobalTheory_TwLat_twCent_iff_gram
-- name    : GlobalTheory.TwLat.twCent_iff_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:21:11.492556+00:00
-- url     : https://prove2.me/theorems/bf9c55e6-7b47-54e6-934e-b4cdbdd6b5bd
-- title:
--   Tw Lat: tw Cent iff gram
-- statement:
--   The Tw Lat construction uses the tw Cent iff gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEquivNormOneTorusNonsplit.lean#L16-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEquivNormOneTorusNonsplit.lean#L16-L66

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMatInjective
import Definitions.hex_67.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormLinearIsometryEqMulNormOneTorusStatement
import Definitions.hex_27.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsOfIsCompactClosureZpowersMulStatement
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersMulIntegralUnitStatement
import Definitions.hex_28.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEquivNormOneTorusNonsplit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat

theorem GlobalTheory.TwLat.twCent_iff_gram : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E) (B : GlobalTheory.UnitLemma.InvAlg K) (m : ℕ) (b : Module.Basis (Fin m) K.E B.A) (β : B.A), IsUnit (GlobalTheory.TwLat.gram e b β) → ∀ g : GLw m w, g ∈ twCent (thL m w) (GlobalTheory.TwLat.dlt e b β) ↔ g.valᵀ * GlobalTheory.TwLat.gram e b β * g.val.map (cj w) = GlobalTheory.TwLat.gram e b β := by sorry
