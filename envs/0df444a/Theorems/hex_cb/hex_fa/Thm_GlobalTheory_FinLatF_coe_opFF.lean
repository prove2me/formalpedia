-- Prove2me | Theorems.hex_cb.hex_fa.Thm_GlobalTheory_FinLatF_coe_opFF
-- name    : GlobalTheory.FinLatF.coe_opFF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:11.561665+00:00
-- url     : https://prove2.me/theorems/cbfae2fd-28b9-5a08-9704-195a63633291
-- title:
--   Fin Lat F: coe op FF
-- statement:
--   The Fin Lat F construction uses the coe op FF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAFSmulMemLatOF.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAFSmulMemLatOF.lean#L164-L165

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_61.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCMRealLineAddNoPhase
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
variable {σ : E →ₐ[F] E} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
variable {ξ₀ : E} {ψ : AddChar (AF F) ℂ}

theorem GlobalTheory.FinLatF.coe_opFF (hc : HeisClosedF σ JS JT ξ₀ ψ) (w : 𝓞 E) (x : XFF F E nS nT) (f : GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ) :
    (opFF hc w x f : WOF F E nS nT → ℂ) = phaseF σ JS JT ξ₀ ψ w x • heisOF σ JS JT ξ₀ ψ x f := by sorry
