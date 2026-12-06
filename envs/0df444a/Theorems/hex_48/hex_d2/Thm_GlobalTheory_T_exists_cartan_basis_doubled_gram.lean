-- Prove2me | Theorems.hex_48.hex_d2.Thm_GlobalTheory_T_exists_cartan_basis_doubled_gram
-- name    : GlobalTheory.T.exists_cartan_basis_doubled_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:12.080692+00:00
-- url     : https://prove2.me/theorems/48d239bd-1ac2-5aa2-a24c-cbbb28a10ab9
-- title:
--   T: exists cartan basis doubled gram
-- statement:
--   The T construction uses the exists cartan basis doubled gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanBasisDoubledGramStatement.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanBasisDoubledGramStatement.lean#L17-L25

import Mathlib
import Definitions.hex_26.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanBasisDoubledGram
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_14.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIwasawaOfSmul
import Definitions.hex_4f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanBasisDoubledGramStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.SkewDblIwasawa
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cartan_basis_doubled_gram : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (B : Base F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (θ : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ),
    (∀ i j, σ (J j i) = -J i j) → (∀ w, IsCartan (Complex.I • J.map (B.emb w).1) (θ w)) →
    ∀ {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}, Q = dblGram finSumFinEquiv Jᵀ →
    ∃ a : GL (Fin n) (AF F ⊗[F] E), ∀ w : InfinitePlace F,
      HasIwasawa σ Q (KArch σ Q w (Formalism.UG.bc (compInf F E w) a)) ∧
      ∀ k : GArch σ Q w, k ∈ KArch σ Q w (Formalism.UG.bc (compInf F E w) a) ↔
        Commute ((GlobalTheory.AdelicU.matHom w.Completion σ Q k).1.map (infEmb (B.emb w))) (blkMat finSumFinEquiv (θ w) (-θ w)) := by sorry
