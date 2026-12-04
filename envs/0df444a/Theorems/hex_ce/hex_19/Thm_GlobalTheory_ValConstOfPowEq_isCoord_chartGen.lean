-- Prove2me | Theorems.hex_ce.hex_19.Thm_GlobalTheory_ValConstOfPowEq_isCoord_chartGen
-- name    : GlobalTheory.ValConstOfPowEq.isCoord_chartGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:45.588904+00:00
-- url     : https://prove2.me/theorems/ce19df9c-5a73-5b7e-94fd-5fd52b3afe3f
-- title:
--   Val Const Of Pow Eq: is Coord chart Gen
-- statement:
--   The Val Const Of Pow Eq construction uses the is Coord chart Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L140-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L140-L186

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

theorem GlobalTheory.ValConstOfPowEq.isCoord_chartGen {R C : Type} [CommRing R] [Field C] [Algebra R C] (D : LB Z)
    (sig : (D.pull (genericι f)).Gen) (hsig : sig.IsGen) (ybar : Spec (.of R) ⟶ Z)
    (y : Spec (.of C) ⟶ genericFibre f)
    (hy : y ≫ genericι f = Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar)
    (j₀ : D.ι) (hj₀ : ybar ⁻¹ᵁ D.U j₀ = ⊤) :
    IsCoord f D sig ybar y (chartGen D ybar j₀ hj₀)
      (Units.map (Scheme.ΓSpecIso (.of C)).hom.hom.toMonoidHom
        (res (top_le_generic D ybar y hy j₀ hj₀) (pullU y _ (sig.s (fun _ => j₀))))) := by sorry
