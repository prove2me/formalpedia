-- Prove2me | Theorems.hex_87.hex_c2.Thm_GlobalTheory_T_finiteAdele_iso_component_zero_of_infinitely_divisible
-- name    : GlobalTheory.T.finiteAdele_iso_component_zero_of_infinitely_divisible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:59:30.419486+00:00
-- url     : https://prove2.me/theorems/87c28d1d-c916-5733-a85f-b9d6649c4725
-- title:
--   T: finite Adele iso component zero of infinitely divisible
-- statement:
--   The T construction uses the finite Adele iso component zero of infinitely divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdeleIsoComponentZeroOfInfinitelyDivisibleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdeleIsoComponentZeroOfInfinitelyDivisibleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdeleIsoComponentZeroOfInfinitelyDivisible
import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_85.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdeleIsoComponentZeroOfInfinitelyDivisibleStatement
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteAdele_iso_component_zero_of_infinitely_divisible : ∀ {F E F' E' : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field F'] [NumberField F'] [Field E'] [NumberField E'] [Algebra F' E'] (iE : E' ≃+* E) (iA : AfE F' E' ≃+* AfE F E), (∀ x : E', iA (x ⊗ₜ[F'] 1) = iE x ⊗ₜ[F] 1) → (∀ y, iA y ∈ RInt F E ↔ y ∈ RInt F' E') → ∀ (ι : AfE F' E' ≃+* FiniteAdeleRing (𝓞 E') E'), GlobalTheory.TwU.IsAdIso ι → ∀ (z : AfE F E) (ℓ D : ℕ), 0 < ℓ → 0 < D → (∀ n : ℕ, (((D : E) / (ℓ : E) ^ n) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * z ∈ RInt F E) → ∀ (P : HeightOneSpectrum (𝓞 E')), ((ℓ : ℕ) : 𝓞 E') ∈ P.asIdeal → ι (iA.symm z) P = 0 := by sorry
