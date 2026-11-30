-- Prove2me | Theorems.hex_6c.hex_28.Thm_Formalism_IndefR_Datum_polySubst_X
-- name    : Formalism.IndefR.Datum.polySubst_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:45:19.376158+00:00
-- url     : https://prove2.me/theorems/6c28a529-a197-5c68-9a44-04d549ff29e2
-- title:
--   Datum: poly Subst X
-- statement:
--   The Datum construction uses the poly Subst X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DatumFock.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DatumFock.lean#L56-L58

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_38.hex_c8.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}

theorem Formalism.IndefR.Datum.polySubst_X (p : D.what₂.Tau → ℕ) (k₁ : complexSquareMatrixFamily D p) (k₂ : complementBlockMatrixFamily D m p) (h : HFam D n) (x : FVar D m n) :
    polySubst p k₁ k₂ h (MvPolynomial.X x) = substVar p k₁ k₂ h x := by sorry
