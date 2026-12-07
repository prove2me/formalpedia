-- Prove2me | Theorems.hex_73.hex_33.Thm_GlobalTheory_T_cusp_form_constant_term_vanishes
-- name    : GlobalTheory.T.cusp_form_constant_term_vanishes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:16:03.911722+00:00
-- url     : https://prove2.me/theorems/73338eeb-5a95-553c-ae1d-46b63ff24905
-- title:
--   T: cusp form constant term vanishes
-- statement:
--   The T construction uses the cusp form constant term vanishes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormConstantTermVanishesStatement.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormConstantTermVanishesStatement.lean#L9-L18

import Mathlib
import Definitions.hex_b2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishes
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_51.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishesStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cusp_form_constant_term_vanishes : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
    ∀ (K : Subgroup (GAd σ J)) (S : Finset (Fin r)), (∀ k ∈ S, ∀ i ≤ k, i ∈ S) → ∀ i ∈ S,
    ∀ (φc : GAd σ J → ℂ), GlobalTheory.StdPar.IsCuspOn σ J X Y S K φc → ∀ (s : Fin r → ℂ), GlobalTheory.StdPar.IsExponent σ J X Y S φc s →
    ∀ (e : (AF F ⊗[F] E)ˣ) (h : GAd σ J), GlobalTheory.LeviBlockRealization.IsBlockCentre σ J X Y i e h →
    ∀ (L : List ℂ), polyAt (GlobalTheory.LeviBlockRealization.leftTr σ J h)
        (L.map fun c => c * (((GlobalTheory.Doubling.absE F E e : ℝ) ^ (((n : ℝ) - 1) / 2 - (i : ℝ)) : ℝ) : ℂ)) φc = 0 →
      ∃ c ∈ L, ‖c‖ = (GlobalTheory.Doubling.absE F E e : ℝ) ^ (s i).re := by sorry
