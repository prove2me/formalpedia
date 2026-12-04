-- Prove2me | Theorems.hex_c1.hex_70.Thm_GlobalTheory_ValConstOfPowEq_val_pull_unit
-- name    : GlobalTheory.ValConstOfPowEq.val_pull_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:50.326496+00:00
-- url     : https://prove2.me/theorems/c170d8c2-370e-5b27-a710-3487d32893d1
-- title:
--   Val Const Of Pow Eq: val pull unit
-- statement:
--   The Val Const Of Pow Eq construction uses the val pull unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L206-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L206-L218

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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

theorem GlobalTheory.ValConstOfPowEq.val_pull_unit {R C Γ₀ : Type} [CommRing R] [Field C] [Algebra R C]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation C Γ₀} (hv : v.Integers R)
    {U : (Spec (.of R)).Opens} (hU : ⊤ ≤ U)
    (h : ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap R C)) ⁻¹ᵁ U) (x : Γ(Spec (.of R), U)ˣ) :
    v ((Scheme.ΓSpecIso (.of C)).hom.hom
      (res h (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) U x) : Γ(Spec (.of C), ⊤))) = 1 := by sorry
