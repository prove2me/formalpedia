-- Prove2me | Theorems.hex_4d.hex_35.Thm_GlobalTheory_ValConstOfPowEq_eval_constUnit
-- name    : GlobalTheory.ValConstOfPowEq.eval_constUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:21:51.847738+00:00
-- url     : https://prove2.me/theorems/4d3514d0-b46b-513d-8fe5-d25c32a19131
-- title:
--   Val Const Of Pow Eq: eval const Unit
-- statement:
--   The Val Const Of Pow Eq construction uses the eval const Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L223-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L223-L254

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}

theorem GlobalTheory.ValConstOfPowEq.eval_constUnit {R C : Type} [CommRing R] [Field C] [Algebra R C] (ϖ : O) (hϖ : Irreducible ϖ)
    (φ : O →+* R) (ybar : Spec (.of R) ⟶ Z) (hf : ybar ≫ f = Spec.map (CommRingCat.ofHom φ))
    (y : Spec (.of C) ⟶ genericFibre f)
    (hy : y ≫ genericι f = Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar)
    (h : ⊤ ≤ y ⁻¹ᵁ ⊤) :
    (Scheme.ΓSpecIso (.of C)).hom.hom
      (res h (pullU y ⊤ (constUnit (genericStr f) (unifUnit ϖ hϖ))) : Γ(Spec (.of C), ⊤)) =
      algebraMap R C (φ ϖ) := by sorry
