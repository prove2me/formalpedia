-- Prove2me | Theorems.hex_4f.hex_b2.Thm_Formalism_UG_P_wlocal_eval_rowGen
-- name    : Formalism.UG.P.wlocal_eval_rowGen
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:29:00.393481+00:00
-- url     : https://prove2.me/theorems/4fb21bc3-7839-4775-add7-308b8b4a780b
-- title:
--   P: wlocal eval row Gen
-- statement:
--   The P construction uses the wlocal eval row Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Wlocal.lean#L56-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Wlocal.lean#L56-L72

import Definitions.hex_2a.hex_90.Def_Formalism_SatakeDualWeyl_StatementW
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.UG Formalism.UG.P
open Formalism.GradedWeylDivisibility
variable {R : Type} [CommRing R]

theorem Formalism.UG.P.wlocal_eval_rowGen {r n : ℕ} (a b : Fin r) (c : R) (f : MvPolynomial (Fin r × Fin n) R) :
    Polynomial.eval (C c) (rowGen R b a f) = rowAct R (wlocal_E a b c) f := by sorry
