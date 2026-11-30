-- Prove2me | Theorems.hex_d0.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodBasisCentralIdempotents_exists_isGoodBasis
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.exists_isGoodBasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:06:26.458414+00:00
-- url     : https://prove2.me/theorems/d08960a4-61f7-5e13-986b-a19b4995187b
-- title:
--   Good Basis Central Idempotents: exists is Good Basis
-- statement:
--   The Good Basis Central Idempotents construction uses the exists is Good Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspLatticeAnyLevel.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspLatticeAnyLevel.lean#L31-L38

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith
open scoped TensorProduct
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.exists_isGoodBasis (A : FormsL LL Ks WL W G) (J0 : Subgroup G) (lam0 : J0 →* LLˣ) (eC : G → LL)
    [FiniteDimensional LL (A.Wgood J0 lam0 eC)] :
    ∃ b : Fin (Module.finrank LL (A.Wgood J0 lam0 eC)) → WL, IsGoodBasis A J0 lam0 eC b := by sorry
