-- Prove2me | Theorems.hex_b1.hex_5a.Thm_GlobalTheory_WittHyperbolicPairing_hp_iff
-- name    : GlobalTheory.WittHyperbolicPairing.hp_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:01.81528+00:00
-- url     : https://prove2.me/theorems/b15a4699-8828-5f47-bbf6-0039463e6c14
-- title:
--   Witt Hyperbolic Pairing: hp iff
-- statement:
--   The Witt Hyperbolic Pairing construction uses the hp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L19-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorNonzeroPairings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittHyperbolicPairing
variable {E : Type} [Field E] {n : ℕ}

theorem GlobalTheory.WittHyperbolicPairing.hp_iff (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (a b : Matrix (Fin n) (Fin 1) E) :
    Formalism.UG.cT σ a * J * b = 0 ↔ hp σ J a b = 0 := by sorry
