-- Prove2me | Theorems.hex_8a.hex_71.Thm_GlobalTheory_ValConstOfPowEq_top_le_special
-- name    : GlobalTheory.ValConstOfPowEq.top_le_special
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:47.070489+00:00
-- url     : https://prove2.me/theorems/8a71c16d-72b2-5f33-9f48-f9249090dd20
-- title:
--   Val Const Of Pow Eq: top le special
-- statement:
--   The Val Const Of Pow Eq construction uses the top le special property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L126-L133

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

theorem GlobalTheory.ValConstOfPowEq.top_le_special {R C : Type} [CommRing R] [Field C] [Algebra R C] (D : LB Z)
    (ybar : Spec (.of R) ⟶ Z) (j₀ : D.ι) (hj₀ : ybar ⁻¹ᵁ D.U j₀ = ⊤) :
    ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap R C)) ⁻¹ᵁ (D.pull ybar).U (fun _ => j₀) := by sorry
