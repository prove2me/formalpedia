-- Prove2me | Theorems.hex_58.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_inv_mul_kAt_mul_22fb72116fc3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_inv_mul_kAt_mul_22fb72116fc3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:19.775568+00:00
-- url     : https://prove2.me/theorems/582fc1cc-bf17-5cf8-b8b2-6603f99d74a9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inv mul k At mul 22fb72116fc3: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inv mul k At mul 22fb72116f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inv mul k At mul 22fb72116fc3 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inv mul k At mul 22fb72116fc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L102-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L102-L119

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmMulRightOfIsCMExt
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_b8.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FrameFamilyRightTranslate
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Transl
variable {D : D7}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_inv_mul_kAt_mul_22fb72116fc3 (hθ : IsInfFam θ) (V : HSp D) (b : GA D V) (τ : D.what₂.Tau) {e : Fin V.rank → Bool}
    {P : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm e * P = gramAt D V τ)
    (k : Formalism.REAL.KG e) :
    b⁻¹ * kAt θ V τ e (P * (infMat D.sp.cm.sig V.gram (θ τ) b)⁻¹) k * b = kAt θ V τ e P k := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Transl».«inv_mul_kAt_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_inv_mul_kAt_mul_22fb72116fc3
