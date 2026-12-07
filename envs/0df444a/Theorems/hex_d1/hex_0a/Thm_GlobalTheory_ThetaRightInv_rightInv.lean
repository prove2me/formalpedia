-- Prove2me | Theorems.hex_d1.hex_0a.Thm_GlobalTheory_ThetaRightInv_rightInv
-- name    : GlobalTheory.ThetaRightInv.rightInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:44.260545+00:00
-- url     : https://prove2.me/theorems/d10a6c9f-1e6d-5b21-a0cd-d956bbca83cd
-- title:
--   Theta Right Inv: right Inv
-- statement:
--   The Theta Right Inv construction uses the right Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualThetaLiftLeftInvariant.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualThetaLiftLeftInvariant.lean#L41-L64

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_b9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRightOfMem
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualThetaLiftLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThetaRightInv

theorem GlobalTheory.ThetaRightInv.rightInv : GlobalTheory.Published.SiegelSetUnitary → ThetaBasic → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W)
    (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G.q = 0 → ∀ Φ' ∈ schA F (Fin a' × Fin (a + a')),
    ∀ (g : UA σ G.V'.J) (h : UA σ G.W.J), G.M'.I om' (om' (g, 1) Φ') h = G.M'.I om' Φ' h := by sorry
