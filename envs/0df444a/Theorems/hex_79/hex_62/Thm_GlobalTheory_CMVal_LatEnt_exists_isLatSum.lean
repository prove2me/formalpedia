-- Prove2me | Theorems.hex_79.hex_62.Thm_GlobalTheory_CMVal_LatEnt_exists_isLatSum
-- name    : GlobalTheory.CMVal.LatEnt.exists_isLatSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:17.0434+00:00
-- url     : https://prove2.me/theorems/7962086f-8cb4-57a0-bdaa-024a93b436c7
-- title:
--   Lat Ent: exists is Lat Sum
-- statement:
--   The Lat Ent construction uses the exists is Lat Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEntireLatticeSumOfHeckeLContinuation.lean#L352-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEntireLatticeSumOfHeckeLContinuation.lean#L352-L451

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdealsStatement
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesModStatement
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrderStatement
import Definitions.hex_86.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmRingClassOrderUnitsEqMaxRealSubfieldUnitsStatement
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_bf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E] {r : HeightOneSpectrum (𝓞 E) → WithZero (Multiplicative ℤ)} {χ : HChar E}

theorem GlobalTheory.CMVal.LatEnt.exists_isLatSum : (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ) (m : I → ℤ) (χ : HChar E), IsCMType φ → IsUnitary χ → HasInf χ φ m → (∃ i, m i ≠ 0) → ∃ Λ, IsHeckeL χ Λ) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ → ∀ (s : ℕ) (κ : I → ℕ) (𝔣 c : Ideal (OF E)) (χ : HChar E), UnramFin E → 1 ≤ s → IsBaseCond 𝔣 → 𝔣 ∣ c → c ≠ ⊥ → IsUnitary χ → HasInf χ φ (fun i => (κ i : ℤ) + s) → (∀ y ∈ hatOUnits c, finPart χ y = 1) → ∀ y : (Af E)ˣ, ∃ S, IsLatSum φ (2 * s) κ (lattice c y) S := by sorry
