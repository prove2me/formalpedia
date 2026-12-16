-- Prove2me | Theorems.hex_4d.hex_56.Thm_GlobalTheory_ThetaDerivFirst_rest_fin
-- name    : GlobalTheory.ThetaDerivFirst.rest_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:04:34.795341+00:00
-- url     : https://prove2.me/theorems/4d56669d-64d2-5564-9986-d44778ea8429
-- title:
--   Theta Deriv First: rest fin
-- statement:
--   The Theta Deriv First construction uses the rest fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMatchedDescentIdentity.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMatchedDescentIdentity.lean#L17-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomialStatement
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamilyStatement
import Definitions.hex_d9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMatchedDescentIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Filter Topology
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThetaDerivFirst

theorem GlobalTheory.ThetaDerivFirst.rest_fin {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (f : SInf F κ) {φ : (κ → Af F) → ℂ}
    (hφ : φ ∈ SB (κ → Af F)) : Rest (evI F) ⇑f (fun x : κ → AF F => φ fun i => (x i).2) := by sorry
