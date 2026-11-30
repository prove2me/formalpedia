-- Prove2me | Theorems.hex_7a.hex_ee.Thm_Formalism_MainNotions_EmbeddingTypes_rank_le_col
-- name    : Formalism.MainNotions.EmbeddingTypes.rank_le_col
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:19:19.615956+00:00
-- url     : https://prove2.me/theorems/7aee2588-e36a-5973-b498-573c8627815d
-- title:
--   Embedding Types: rank le col
-- statement:
--   The Embedding Types construction uses the rank le col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L41-L65

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [Fintype (K →ₐ[Qp] LL)]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [FiniteDimensional LL V] [TopologicalSpace V] [IsModuleTopology LL V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul LL V] (ρ : Representation LL G V)

theorem Formalism.MainNotions.EmbeddingTypes.rank_le_col (hBK : BlochKatoDim PD LL) (hS : Splits LL (K := K) (Qp := Qp))
    (hc : ∀ x, Continuous fun g => ρ g x) (hcr : IsCrys PD ρ) (h0 : H0V ρ = ⊥)
    (hF : FilCount PD ρ) (m : ℕ)
    (hJ : ∀ τ : K →ₐ[Qp] LL, ∃ C L : Finset ℤ, (∀ a ∈ C, 0 < a) ∧ L.card ≤ m ∧
      ∀ a, multV PD ρ τ a = if a ∈ C ∪ L then 1 else 0) :
    finrank LL (FiniteCohomology PD ρ) ≤ finrank Qp K * m := by sorry
