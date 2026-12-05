-- Prove2me | Theorems.hex_58.hex_31.Thm_GlobalTheory_Mem_Col2_MetricTie_norm_step
-- name    : GlobalTheory.Mem.Col2.MetricTie.norm_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:23:37.582798+00:00
-- url     : https://prove2.me/theorems/583129b7-5c4f-5193-be0c-bfca1fdd8dec
-- title:
--   Metric Tie: norm step
-- statement:
--   The Metric Tie construction uses the norm step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOfIsON.lean#L134-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOfIsON.lean#L134-L155

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MetricTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.DivisionValues Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)

theorem GlobalTheory.Mem.Col2.MetricTie.norm_step (S : GStep E K n) (hF : FOk emb σ) (hS : S.Ok) (h : (S.fam emb lam).Ok) [Fintype S.Cl]
    {lam' : ι → DomWeight n} (hl : nfAll lam = nfAll lam') {sh : ι → ℤ} (hsh : sh = shiftOf lam)
    {G G' : ι → Matrix (Fin n) (Fin n) ℂ} (hG' : ∀ τ, G' τ = 1) (eY : Fr emb σ n → Frames G) (hY : ∀ y, (eY y).1 = y.1)
    (s : K →+* ℂ) (x : (S.hlat emb lam h).V) (Pc : S.Cl → MvPolynomial (ι × Fin n × Fin n) K)
    (hP : ∀ c z, S.embF emb σ lam h x c z = fnOf G sh 1 (MvPolynomial.map σ (Pc c)) (eY z))
    (o : Frames G') (ho : o.IsON) :
    (Formalism.HermitianLatticesTheory.majAt (S.hlat emb lam h).b (S.hlat emb lam h).X (InfinitePlace.mk s) x x).re =
      ∑ c : S.Cl, (((Nat.card (S.Stab c) : ℕ) : ℂ)⁻¹).re * (∏ τ, ‖(o.1 τ).det‖ ^ (2 * sh τ)) *
        (nfAll lam' (subP o.1 (MvPolynomial.map s (Pc c))) (subP o.1 (MvPolynomial.map s (Pc c)))).re := by sorry
