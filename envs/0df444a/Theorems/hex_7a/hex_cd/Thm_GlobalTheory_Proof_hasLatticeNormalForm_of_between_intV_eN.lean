-- Prove2me | Theorems.hex_7a.hex_cd.Thm_GlobalTheory_Proof_hasLatticeNormalForm_of_between_intV_eN
-- name    : GlobalTheory.Proof.hasLatticeNormalForm_of_between.intV_eN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:30:48.801426+00:00
-- url     : https://prove2.me/theorems/7acd5801-ebe8-56f3-a78d-00f377c826f5
-- title:
--   has Lattice Normal Form of between: int V e N
-- statement:
--   The has Lattice Normal Form of between construction uses the int V e N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L18-L23

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormBoundsUnfolding
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetween
import Theorems.hex_7e.hex_87.Thm_GlobalTheory_Proof_latticeSandwich_of_latticeNormalForm_intV_eN
import Theorems.hex_d9.hex_1e.Thm_GlobalTheory_QNormal_intV_eN
import Theorems.hex_61.hex_04.Thm_GlobalTheory_T_normal_form_bounds_unfolding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.hasLatticeNormalForm_of_between
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.Proof.normal_form_bounds_unfolding
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n c : ℕ}
omit [StarRing E]

theorem GlobalTheory.Proof.hasLatticeNormalForm_of_between.intV_eN (P : HeightOneSpectrum (𝓞 E)) (N s : ℕ) : IntV P (Loc.eN E N s) := by sorry
