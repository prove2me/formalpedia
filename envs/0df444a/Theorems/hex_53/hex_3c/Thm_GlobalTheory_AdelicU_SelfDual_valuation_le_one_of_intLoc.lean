-- Prove2me | Theorems.hex_53.hex_3c.Thm_GlobalTheory_AdelicU_SelfDual_valuation_le_one_of_intLoc
-- name    : GlobalTheory.AdelicU.SelfDual.valuation_le_one_of_intLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:51:22.506441+00:00
-- url     : https://prove2.me/theorems/533cb338-b799-5cae-a084-5d2a1c2e54a4
-- title:
--   Self Dual: valuation le one of int Loc
-- statement:
--   The Self Dual construction uses the valuation le one of int Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L75-L92

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.AdelicU.SelfDual.valuation_le_one_of_intLoc {v : HeightOneSpectrum (𝓞 F)} (φ : E →ₗ[F] F)
    (hφ : ∀ x : 𝓞 E, φ x ∈ (algebraMap (𝓞 F) F).range) {e : E} (h : inclR (Fv F v) e ∈ intLoc F E v) :
    v.valuation F (φ e) ≤ 1 := by sorry
