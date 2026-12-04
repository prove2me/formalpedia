-- Prove2me | Theorems.hex_8a.hex_da.Thm_GlobalTheory_AdIsom_gram_mix
-- name    : GlobalTheory.AdIsom.gram_mix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:13:49.105409+00:00
-- url     : https://prove2.me/theorems/8ada9c16-9b33-5f1e-a216-ed3c39b111c6
-- title:
--   Ad Isom: gram mix
-- statement:
--   The Ad Isom construction uses the gram mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L28-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L28-L51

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

theorem GlobalTheory.AdIsom.gram_mix (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) {n : ℕ} (J : Matrix (Fin n) (Fin n) A)
    {e : A} (he : e * e = e) (he' : σ e * σ e = σ e) (h0 : e * σ e = 0) (M M' β : GL (Fin n) A)
    (h1 : cT σ M.val * J * M'.val = 1) (h2 : cT σ M'.val * J * M.val = 1) (h3 : cT σ β.val * J * β.val = 1) :
    cT σ (mixGL he M (mixGL he' M' β)).val * J * (mixGL he M (mixGL he' M' β)).val = 1 := by sorry
