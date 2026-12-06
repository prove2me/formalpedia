-- Prove2me | Theorems.hex_5b.hex_64.Thm_GlobalTheory_NormOneUnit_prod_twist
-- name    : GlobalTheory.NormOneUnit.prod_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:49:07.161772+00:00
-- url     : https://prove2.me/theorems/5b64ce56-9cce-51e1-8e63-112288fd495c
-- title:
--   Norm One Unit: prod twist
-- statement:
--   The Norm One Unit construction uses the prod twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOfStarEq.lean#L879-L913
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOfStarEq.lean#L879-L913

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
variable {X : Fields} {Pr : Primes X}
variable {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} (mu : Tup X.F X.E X.K S)

theorem GlobalTheory.NormOneUnit.prod_twist (hX : X.Ok) (hsel : IsSel X sel)
    (hu : ∀ v : HeightOneSpectrum (𝓞 X.F), v.asIdeal.ramificationIdxIn (𝓞 X.E) = 1) {σ₀ : X.K →+* ℂ} {ξ : HChar X.E}
    (h : GlobalTheory.Mem.Col2.Reads σ₀ (mu : Chr X.F X.E X.K) ξ) {x z : X.Eˣ} (hxz : (x : X.E) = z * star (x : X.E))
    (hz : ∀ P : HeightOneSpectrum (𝓞 X.E), P.valuation X.E (z : X.E) = 1) :
    ∏ P ∈ QE sel (mu : Chr X.F X.E X.K), ξ.locK P z = 1 := by sorry
