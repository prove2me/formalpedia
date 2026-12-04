-- Prove2me | Theorems.hex_d7.hex_d3.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_eop_dia
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.eop_dia
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:57:07.719355+00:00
-- url     : https://prove2.me/theorems/d7d32988-309a-5dce-b7e0-86a0c8b661c9
-- title:
--   Unramified Diagonal: eop dia
-- statement:
--   The Unramified Diagonal construction uses the eop dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/TrpDia.lean#L47-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/TrpDia.lean#L47-L96

import Definitions.hex_ea.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
import Definitions.hex_18.hex_14.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_TrpDia
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.eop_dia (T : Forms0 D u) (hE : EDiaSame0F T) (v : (D.mem u).A.vT)
    (a : ((D.mem u).A.Fv v)ˣ) (ψ : Fn D u 0) (hψ : ψ ∈ (D.fm u).Fi 0) :
    Eop D u 0 v (dia D u 0 v a ψ) = Eop D u 0 v ψ := by sorry
