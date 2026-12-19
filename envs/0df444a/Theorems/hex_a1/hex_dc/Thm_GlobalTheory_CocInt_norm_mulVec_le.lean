-- Prove2me | Theorems.hex_a1.hex_dc.Thm_GlobalTheory_CocInt_norm_mulVec_le
-- name    : GlobalTheory.CocInt.norm_mulVec_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:25:33.357981+00:00
-- url     : https://prove2.me/theorems/a1dc1637-0d34-54b0-b8a6-d4c6c83d68f1
-- title:
--   Coc Int: norm mul Vec le
-- statement:
--   The Coc Int construction uses the norm mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisCocycleIntegralAfterScaling.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisCocycleIntegralAfterScaling.lean#L150-L154

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_e1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadicStatement
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCocycleIntegralAfterScaling
import Theorems.hex_12.hex_f0.Thm_GlobalTheory_SmoothGlob_norm_mulVec_le
import Theorems.hex_f1.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_norm_mulVec_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CocInt
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CocInt.norm_mulVec_le {c : Coef l} (M : Matrix (Fin 2) (Fin 2) (Qbar l)) (hM : ∀ i j, M i j ∈ c.O)
    (v : Fin 2 → Qbar l) (i : Fin 2) : ‖(M *ᵥ v) i‖ ≤ ‖v 0‖ + ‖v 1‖ := by sorry
