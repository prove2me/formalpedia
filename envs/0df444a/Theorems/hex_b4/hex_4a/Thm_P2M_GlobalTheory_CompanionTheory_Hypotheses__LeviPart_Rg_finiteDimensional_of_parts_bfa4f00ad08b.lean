-- Prove2me | Theorems.hex_b4.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Rg_finiteDimensional_of_parts_bfa4f00ad08b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Rg_finiteDimensional_of_parts_bfa4f00ad08b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:13:05.051908+00:00
-- url     : https://prove2.me/theorems/b44a5b44-ecf9-5bec-9b3c-983971c74433
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Rg finite Dimensional of parts bfa4f00ad08b: P2 M Global Theory Companion Theory Hypotheses  Levi Part Rg finite Dimensional of parts bfa4f00a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Rg finite Dimensional of parts bfa4f00ad08b construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Rg finite Dimensional of parts bfa4f00ad08b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteDimensionalOfParts.lean#L20-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteDimensionalOfParts.lean#L20-L60

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_fd.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviPartsCommuteStatement
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupPartsStatement
import Definitions.hex_a4.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProductStatement
import Definitions.hex_22.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteSlicesUPart
import Definitions.hex_85.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteSlicesGlPart
import Definitions.hex_5d.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteDimensionalOfParts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Rg
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Rg_finiteDimensional_of_parts_bfa4f00ad08b {G : Type} [Group G] {ι : Type} [Fintype ι] [DecidableEq ι] (H : ι → Subgroup G)
    (hcomm : Pairwise fun i j : ι => ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y) (L : Subgroup G) (hgen : L = ⨆ i, H i)
    (𝓒 : Set (G → ℂ)) (B : Finset G)
    (hB : ∀ φ ∈ Submodule.span ℂ 𝓒, (∀ b ∈ B, ∀ g ∈ L, φ (g * b) = 0) → φ = 0)
    (hcore : ∀ i b, FiniteDimensional ℂ (Submodule.span ℂ (sliceSet 𝓒 (H i) L b))) :
    FiniteDimensional ℂ (Submodule.span ℂ 𝓒) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Rg».«finiteDimensional_of_parts» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Rg_finiteDimensional_of_parts_bfa4f00ad08b
