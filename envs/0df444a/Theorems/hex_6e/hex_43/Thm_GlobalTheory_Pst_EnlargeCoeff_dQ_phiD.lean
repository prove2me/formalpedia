-- Prove2me | Theorems.hex_6e.hex_43.Thm_GlobalTheory_Pst_EnlargeCoeff_dQ_phiD
-- name    : GlobalTheory.Pst.EnlargeCoeff.dQ_phiD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:32:29.232349+00:00
-- url     : https://prove2.me/theorems/6e438fcd-77d0-58c8-94c4-8d89a80f1ce5
-- title:
--   Enlarge Coeff: d Q phi D
-- statement:
--   The Enlarge Coeff construction uses the d Q phi D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L109-L110

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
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
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.EnlargeCoeff
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {LL LL' : Type} [Field LL] [Algebra ℚ_[l] LL]
  [Field LL'] [Algebra ℚ_[l] LL']
  {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
  [AddCommGroup V'] [Module LL' V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL' V']
  (f : V →ₗ[ℚ_[l]] V')
variable {K : FinExt l} {ρ : Representation LL ↥(GK K) V} {ρ' : Representation LL' ↥(GK K) V'} {f}
variable (hf : ∀ g v, f (ρ g v) = ρ' g (f v))
include hf

theorem GlobalTheory.Pst.EnlargeCoeff.dQ_phiD (x : ↥(Dpst P ρ)) : dQ P hf (phiD P ρ x) = phiD P ρ' (dQ P hf x) := by sorry
