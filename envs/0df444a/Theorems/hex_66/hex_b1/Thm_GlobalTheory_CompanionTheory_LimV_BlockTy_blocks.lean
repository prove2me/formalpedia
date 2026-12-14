-- Prove2me | Theorems.hex_66.hex_b1.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_blocks
-- name    : GlobalTheory.CompanionTheory.LimV.BlockTy.blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:50:32.919657+00:00
-- url     : https://prove2.me/theorems/66b1adf6-5540-57c1-a919-7a86901b6323
-- title:
--   Block Ty: blocks
-- statement:
--   The Block Ty construction uses the blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitBlockTypes.lean#L213-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitBlockTypes.lean#L213-L260

import Mathlib
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
import Definitions.hex_02.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestriction
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_d1.hex_2b.Thm_GlobalTheory_HolDS_InU_blocks
import Theorems.hex_cf.hex_eb.Thm_GlobalTheory_TameLabels_blocks
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.BlockTy
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N r s : ℕ}

theorem GlobalTheory.CompanionTheory.LimV.BlockTy.blocks {K : Subgroup (GL (Fin (r + s)) (Af E))} {W : Submodule ℂ (Kinf E (r + s) → ℂ)}
    [FiniteDimensional ℂ W] {T : Finset (GL (Fin (r + s)) (Af E))}
    (hT : ∀ g : GA E (r + s), ∃ (x : BlockIx (r + s) r → Ad E) (m : GA E r × GA E s) (t : GL (Fin (r + s)) (Af E))
      (k : Kinf E (r + s)) (l : GL (Fin (r + s)) (Af E)), t ∈ T ∧ l ∈ K ∧
      g = unip x * lev (Ad E) r s m * finGL E (r + s) t * infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) l)
    {V : Submodule ℂ (Sm E (r + s))} {V₁ : Submodule ℂ (Sm E r)} {V₂ : Submodule ℂ (Sm E s)} {z₁ z₂ : ℂ}
    (hty : PositivityTheory.Rg.BcB.SpectralAccumulation.HasType K W V) (hemb : Emb V (MemInd2 (tw V₁ z₁) (tw V₂ z₂))) :
    ∃ t ∈ T, PositivityTheory.Rg.BcB.SpectralAccumulation.HasType (Slice1.levelOne s K t ⊓ KO E r) (resL r s W) V₁ ∧
      PositivityTheory.Rg.BcB.SpectralAccumulation.HasType (SliceR.levelTwo K t ⊓ KO E s) (resR r s W) V₂ := by sorry
