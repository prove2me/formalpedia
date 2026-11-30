-- Prove2me | Theorems.hex_4a.hex_5c.Thm_GlobalTheory_CMVal_LatEnt_box_entire
-- name    : GlobalTheory.CMVal.LatEnt.box_entire
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:36:12.556322+00:00
-- url     : https://prove2.me/theorems/4a5c9954-8ad8-55b3-8111-d3312bb860ce
-- title:
--   Lat Ent: box entire
-- statement:
--   The Lat Ent construction uses the box entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEntireLatticeSumOfHeckeLContinuation.lean#L136-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEntireLatticeSumOfHeckeLContinuation.lean#L136-L193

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

theorem GlobalTheory.CMVal.LatEnt.box_entire (hu : IsUnitary χ) {Λ : ℂ → ℂ} (hΛ : IsHeckeL χ Λ) (hr : ∀ w, r w ≤ 1) (hfin : {w | r w ≠ 1}.Finite)
    {U : Subgroup (Af E)ˣ} (hU : U ≤ congr r) (hn : U.relIndex (congr r) ≠ 0) (hχ : ∀ u ∈ U, finPart χ u = 1) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, 1 < s.re → QSum U ((box r).indicator (zterm χ s)) (Z s) := by sorry
