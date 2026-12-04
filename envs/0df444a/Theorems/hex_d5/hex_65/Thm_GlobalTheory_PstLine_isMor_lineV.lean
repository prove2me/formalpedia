-- Prove2me | Theorems.hex_d5.hex_65.Thm_GlobalTheory_PstLine_isMor_lineV
-- name    : GlobalTheory.PstLine.isMor_lineV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:32:53.170819+00:00
-- url     : https://prove2.me/theorems/d5654aae-58ce-5540-a3cf-77f71d898f45
-- title:
--   Pst Line: is Mor line V
-- statement:
--   The Pst Line construction uses the is Mor line V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L414-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L414-L427

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
variable {l : ℕ} [Fact l.Prime]
variable {L₁ L : FinExt l} (hL : L₁.1 ≤ L.1) {a : ℕ}
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O)

theorem GlobalTheory.PstLine.isMor_lineV (r : ↥Gw →* GL (Fin a) ↥L.1) (c : ↥Gw →* GL (Fin 1) ↥L₁.1) (u : Fin a → ↥L.1)
    (hu : ∀ g, (r g : Matrix (Fin a) (Fin a) ↥L.1).mulVec u =
      IntermediateField.inclusion hL ((c g : Matrix (Fin 1) (Fin 1) ↥L₁.1) 0 0) • u) :
    IsMor hL (lineV hL u) (Bw.repE L₁ c) (Bw.repE L r) := by sorry
