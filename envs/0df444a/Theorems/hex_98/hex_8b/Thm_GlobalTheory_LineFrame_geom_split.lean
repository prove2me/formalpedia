-- Prove2me | Theorems.hex_98.hex_8b.Thm_GlobalTheory_LineFrame_geom_split
-- name    : GlobalTheory.LineFrame.geom_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:03:27.912122+00:00
-- url     : https://prove2.me/theorems/988bffcc-c8d1-5b44-8d6c-407d612554d1
-- title:
--   Line Frame: geom split
-- statement:
--   The Line Frame construction uses the geom split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedLocalPlaceExtension.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedLocalPlaceExtension.lean#L18-L45

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Definitions.hex_42.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameDetNeZeroStatement
import Definitions.hex_d9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineParabolicUnipotentBlocksStatement
import Definitions.hex_67.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalDeterminantStatement
import Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusActionStatement
import Definitions.hex_ad.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedLocalPlaceExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section

theorem GlobalTheory.LineFrame.geom_split : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ (h : 2 ≤ a + a') (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
    ∃ (t : E →ₐ[F] Fv F v) (c' : GL (Fin (a + a')) (Fv F v)),
      (∀ n ∈ unipRad (Fv F v) (linePlace h), ∃ u ∈ unip σ G.W H', u ∈ UAt σ G.W (evFin F v) ∧
        (mat u).map (piW t) = ((c' * n * c'⁻¹ : GL (Fin (a + a')) (Fv F v)) : Matrix (Fin (a + a')) (Fin (a + a')) (Fv F v))) ∧
      ∀ x : (w.adicCompletion E)ˣ, ∃ y : (Fv F v)ˣ,
        ((GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) =
          (chrW X.α t y : ℂ) * (absPow (Fv F v) ((a' : ℂ) / 2) y : ℂ) ∧
        ((GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) =
          (chrW X.β t y : ℂ) * (absPow (Fv F v) ((a : ℂ) / 2) y : ℂ) ∧
        ∀ m : UA σ G.W.J, IsLevi (W₁ := W₁) H' (locIdele F w x) 1 m → m ∈ UAt σ G.W (evFin F v) →
          (mat m).map (piW t) = ((c' * leviEmb (Fv F v) (linePlace h) (firstBlockScalar (Fv F v) (a + a') y) * c'⁻¹ :
            GL (Fin (a + a')) (Fv F v)) : Matrix (Fin (a + a')) (Fin (a + a')) (Fv F v)) := by sorry
