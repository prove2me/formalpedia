-- Prove2me | Theorems.hex_7e.hex_c3.Thm_UpperTheory_V_Lit_Bor_sum_cmp
-- name    : UpperTheory.V.Lit.Bor.sum_cmp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:50:39.134802+00:00
-- url     : https://prove2.me/theorems/7ec3c724-36bb-5005-9f4e-808b1b57aa72
-- title:
--   Bor: sum cmp
-- statement:
--   The Bor construction uses the sum cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/DerivativeRightTranslateL2.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/DerivativeRightTranslateL2.lean#L61-L69

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct ComplexOrder
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Bor
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.V.Lit.Bor.sum_cmp {d : ℕ} (m : W ⊗[ℂ] (Fin d → ℂ)) : ∑ i, cmp i m ⊗ₜ[ℂ] (Pi.single i 1 : Fin d → ℂ) = m := by sorry
