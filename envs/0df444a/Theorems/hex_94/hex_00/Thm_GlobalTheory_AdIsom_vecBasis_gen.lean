-- Prove2me | Theorems.hex_94.hex_00.Thm_GlobalTheory_AdIsom_vecBasis_gen
-- name    : GlobalTheory.AdIsom.vecBasis_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:01:50.634959+00:00
-- url     : https://prove2.me/theorems/9400053c-7e05-508e-9e59-f55039e9e014
-- title:
--   Ad Isom: vec Basis gen
-- statement:
--   The Ad Isom construction uses the vec Basis gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L92-L102

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
open Formalism.UG
variable {A : Type} [CommRing A]

theorem GlobalTheory.AdIsom.vecBasis_gen (S : Subring A) {n : ℕ} {e : A} (he : e * e = e) (heS : e ∈ S) (β : GL (Fin n) A)
    (B : Matrix (Fin n) (Fin n) A)
    (h : ∀ y, ((∀ i, ((β⁻¹).val *ᵥ y) i ∈ S) ∧ e • y = y) → ∃ c : Fin n → S, y = B *ᵥ fun i => (c i : A)) :
    ∃ C, B * C = e • (1 : Matrix (Fin n) (Fin n) A) := by sorry
