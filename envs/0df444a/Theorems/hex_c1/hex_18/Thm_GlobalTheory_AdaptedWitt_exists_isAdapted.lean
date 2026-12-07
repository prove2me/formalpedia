-- Prove2me | Theorems.hex_c1.hex_18.Thm_GlobalTheory_AdaptedWitt_exists_isAdapted
-- name    : GlobalTheory.AdaptedWitt.exists_isAdapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:30.87409+00:00
-- url     : https://prove2.me/theorems/c11837c9-d9f1-524c-8a11-3e18667be5ae
-- title:
--   Adapted Witt: exists is Adapted
-- statement:
--   The Adapted Witt construction uses the exists is Adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeAdaptedWittFrame.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeAdaptedWittFrame.lean#L20-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalComplementBasisStatement
import Definitions.hex_4e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeIntegralProjectionStatement
import Definitions.hex_9d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeProjectionCriterionStatement
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAdaptedWittFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.AdaptedWitt

theorem GlobalTheory.AdaptedWitt.exists_isAdapted : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ L₀ : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L₀ → (∀ v, IsSelfDualAt σ J L₀ v) →
    ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
      ∃ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), GlobalTheory.EisLine.IsAdapted σ J X Y L a := by sorry
