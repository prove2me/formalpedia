-- Prove2me | Theorems.hex_7a.hex_e4.Thm_GlobalTheory_Proof_hasLatticeNormalForm_of_between_nfLat_of_eq_zero
-- name    : GlobalTheory.Proof.hasLatticeNormalForm_of_between.nfLat_of_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:30:53.658323+00:00
-- url     : https://prove2.me/theorems/7ae455ff-4dfe-5540-b05c-c09af3f4ef1e
-- title:
--   has Lattice Normal Form of between: nf Lat of eq zero
-- statement:
--   The has Lattice Normal Form of between construction uses the nf Lat of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L61-L64

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormBoundsUnfolding
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetween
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

theorem GlobalTheory.Proof.hasLatticeNormalForm_of_between.nfLat_of_eq_zero (P : HeightOneSpectrum (𝓞 E)) (hc : c = 0) (e : Fin c → ℤ) (z z' : Fin n → E) :
    nfLat P n c e z = nfLat P n c e z' := by sorry
