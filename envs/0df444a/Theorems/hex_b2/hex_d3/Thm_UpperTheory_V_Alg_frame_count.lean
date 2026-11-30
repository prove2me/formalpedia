-- Prove2me | Theorems.hex_b2.hex_d3.Thm_UpperTheory_V_Alg_frame_count
-- name    : UpperTheory.V.Alg.frame_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:27.69838+00:00
-- url     : https://prove2.me/theorems/b2d3deb9-8db8-5888-aebb-898143fe2983
-- title:
--   Alg: frame count
-- statement:
--   The Alg construction uses the frame count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FrameCount.lean#L268-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FrameCount.lean#L268-L307

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_b5.hex_47.Def_ReciprocityTheory_GaloisValuations_ContinuousConstSMulQuotient
import Definitions.hex_3c.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KrullDimQuotientComapEq
import Definitions.hex_ab.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FrameCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.frame_count :
    ∀ (k Γ M : Type) [Field k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M] [ContinuousConstSMul k M]
      (ρ : Representation k Γ M), IsOpen (ρ.ker : Set Γ) → ∀ (F : Frame Γ) [∀ v, IsTopologicalGroup (F.Gv v)] [∀ q, IsTopologicalGroup (F.Gq q)], (∀ q, ∀ n ∈ F.N q, ρ (F.ψ q n) = 1) →
      Module.Finite k (ReciprocityTheory.Gal.H1 ρ) → Module.Finite k (ReciprocityTheory.Gal.H2 ρ) → (∀ v, Module.Finite k (ReciprocityTheory.Gal.H1 (ρ.comp (F.φ v) : Representation k _ M)) ∧ Module.Finite k (ReciprocityTheory.Gal.H2 (ρ.comp (F.φ v) : Representation k _ M))) →
      (∀ q, Module.Finite k (ReciprocityTheory.Gal.H1 (ρ.comp (F.ψ q) : Representation k _ M)) ∧ Module.Finite k (ReciprocityTheory.Gal.H2 (ρ.comp (F.ψ q) : Representation k _ M))) →
      Module.Finite k (F.H1c ρ) ∧ Module.Finite k (F.Ob ρ) ∧
      Module.finrank k (ReciprocityTheory.Gal.H0 ρ) + Module.finrank k (F.H1c ρ) + ∑ v, Module.finrank k (ReciprocityTheory.Gal.H1 (ρ.comp (F.φ v) : Representation k _ M)) + ∑ q, Module.finrank k (ReciprocityTheory.Gal.H1 (ρ.comp (F.ψ q) : Representation k _ M)) + Module.finrank k (ReciprocityTheory.Gal.H2 ρ)
        + Module.finrank k (((∀ v, ReciprocityTheory.Gal.H2 (ρ.comp (F.φ v) : Representation k _ M)) × ∀ q, ReciprocityTheory.Gal.H2 (ρ.comp (F.ψ q) : Representation k _ M)) ⧸
            LinearMap.range ((LinearMap.pi fun v => ReciprocityTheory.Gal.resH2 ρ (F.φ v) (F.hφ v)).prod (LinearMap.pi fun q => ReciprocityTheory.Gal.resH2 ρ (F.ψ q) (F.hψ q)))) =
      ∑ v, Module.finrank k (ReciprocityTheory.Gal.H0 (ρ.comp (F.φ v) : Representation k _ M)) + Module.finrank k (ReciprocityTheory.Gal.H1 ρ) + ∑ q, Module.finrank k (ReciprocityTheory.Gal.H1ur (ρ.comp (F.ψ q) : Representation k _ M) (F.N q)) + Module.finrank k (F.Ob ρ)
        + ∑ v, Module.finrank k (ReciprocityTheory.Gal.H2 (ρ.comp (F.φ v) : Representation k _ M)) + ∑ q, Module.finrank k (ReciprocityTheory.Gal.H2 (ρ.comp (F.ψ q) : Representation k _ M)) := by sorry
