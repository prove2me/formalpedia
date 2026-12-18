-- Prove2me | Theorems.hex_5a.hex_d0.Thm_GlobalTheory_ThKGlobLoc_exists_sum_local
-- name    : GlobalTheory.ThKGlobLoc.exists_sum_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:13:13.736652+00:00
-- url     : https://prove2.me/theorems/5ad0f59a-3f58-5c80-a374-0de1f5c652f4
-- title:
--   Th KGlob Loc: exists sum local
-- statement:
--   The Th KGlob Loc construction uses the exists sum local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataLocalExpansion.lean#L17-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataLocalExpansion.lean#L17-L81

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStableRange
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_59.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKGlobLoc
open Classical

theorem GlobalTheory.ThKGlobLoc.exists_sum_local : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    GlobalTheory.ThK.KP → IsTriple B G X om om' → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M,
    ∃ (m : ℕ) (φ : Fin m → (Fin a × Fin (a + a') → Fv F B.v₁) → ℂ)
      (L : Fin m → ((Fin a × Fin (a + a') → Fv F B.v₁) → ℂ) →ₗ[ℂ] (UA σ G.W.J → ℂ)),
      (∀ j, φ j ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁)) ∧ (∀ j, augAt om B.v₁ ≤ LinearMap.ker (L j)) ∧
      (∀ j, ∀ h ∈ UAt σ G.W (evFin F B.v₁), ∀ ψ ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁),
        ∀ ψ₁ ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁), Acts (evFin F B.v₁) (om (1, h)) ψ ψ₁ →
          ∀ y, L j ψ₁ y = L j ψ (y * h)) ∧
      G.M.I om Φ = ∑ j, L j (φ j) := by sorry
