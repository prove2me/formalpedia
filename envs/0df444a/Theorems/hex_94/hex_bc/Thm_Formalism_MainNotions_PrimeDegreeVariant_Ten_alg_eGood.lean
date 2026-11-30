-- Prove2me | Theorems.hex_94.hex_bc.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_alg_eGood
-- name    : Formalism.MainNotions.PrimeDegreeVariant.Ten.alg_eGood
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:37:27.841468+00:00
-- url     : https://prove2.me/theorems/94bc7528-8f36-535a-80ff-aed9668b7671
-- title:
--   Ten: alg e Good
-- statement:
--   The Ten construction uses the alg e Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L519-L545
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L519-L545

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open Formalism.MainNotions.PrimeDegreeVariant.Ten
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
variable [DecidableEq ι]
variable {P : ι → Type} [∀ i, Fintype (P i)]

theorem Formalism.MainNotions.PrimeDegreeVariant.Ten.alg_eGood {W : Type} [AddCommGroup W] [Module ℂ W] (E : ∀ i, P i → MonoidAlgebra ℂ (G i))
    (good : (∀ i, P i) → Prop) (hid : ∀ i p, E i p * E i p = E i p) (hsum : ∀ i, ∑ p, E i p = 1)
    (Φ : MonoidAlgebra ℂ (∀ i, G i) →ₐ[ℂ] Module.End ℂ W) (F : W) (lab : ∀ i, P i)
    (h : ∀ i p, p ≠ lab i → Φ (plc i (E i p)) F = 0) (hg : good lab) : Φ (eGood E good) F = F := by sorry
