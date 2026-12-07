-- Prove2me | Theorems.hex_4b.hex_4c.Thm_GlobalTheory_ThK_LeviChar_norm_eigen
-- name    : GlobalTheory.ThK.LeviChar.norm_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:29.665398+00:00
-- url     : https://prove2.me/theorems/4b4c4d2d-31f9-51c1-a46d-d1b5ceafb488
-- title:
--   Levi Char: norm eigen
-- statement:
--   The Levi Char construction uses the norm eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCharacterExponentArchimedean.lean#L30-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCharacterExponentArchimedean.lean#L30-L63

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_60.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsolute
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterExponentArchimedean
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LeviChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LeviChar.norm_eigen (hcm : IsCMExt F E σ) {B : Base F E} {d r s : ℕ} {W : Spc F E d} (hW : W.IsSkew σ B r s)
    {k : UA σ W.J} (hk : k ∈ KInf σ W B.emb) {x : Fin d → E} (hx0 : x ≠ 0)
    {t : AE F E} (hkt : mat k *ᵥ incV F x = t • incV F x) (w : InfinitePlace F) : ‖piInf (B.emb w) t‖ = 1 := by sorry
