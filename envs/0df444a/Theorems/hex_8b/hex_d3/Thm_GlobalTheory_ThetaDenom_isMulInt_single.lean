-- Prove2me | Theorems.hex_8b.hex_d3.Thm_GlobalTheory_ThetaDenom_isMulInt_single
-- name    : GlobalTheory.ThetaDenom.isMulInt_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:55:28.263348+00:00
-- url     : https://prove2.me/theorems/8bd31f56-6d3d-54f1-85d1-7cb81e82236d
-- title:
--   Theta Denom: is Mul Int single
-- statement:
--   The Theta Denom construction uses the is Mul Int single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulIntSingle.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulIntSingle.lean#L19-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.ThetaDenom

theorem GlobalTheory.ThetaDenom.isMulInt_single {F : Type} [Field F] [NumberField F] {κ : Type} [DecidableEq κ] (K : ℕ) (i : κ) (t : AF F)
    (ht0 : t.1 = 0) (ht1 : ∀ v, ‖evFin F v t‖ ≤ 1) : IsMulInt F K (Pi.single i ((K : AF F) * t)) := by sorry
