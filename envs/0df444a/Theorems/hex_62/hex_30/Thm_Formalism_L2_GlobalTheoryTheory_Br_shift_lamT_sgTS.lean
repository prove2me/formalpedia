-- Prove2me | Theorems.hex_62.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_Br_shift_lamT_sgTS
-- name    : Formalism.L2.GlobalTheoryTheory.Br.shift_lamT_sgTS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:08:48.054678+00:00
-- url     : https://prove2.me/theorems/6230cfa2-96d9-5cd2-a336-fb70468308b9
-- title:
--   Br: shift lam T sg TS
-- statement:
--   The Br construction uses the shift lam T sg TS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/RestrictionSymmetric.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/RestrictionSymmetric.lean#L31-L45

import Definitions.hex_ca.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrExistsOfRestS
import Definitions.hex_5d.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_RestrictionSymmetric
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.shift_lamT_sgTS (Tf : FormsTiedSym D u Ch chOf) (τ : D.what₂.Tau) :
    shiftOf (lamT u D.R.m) τ = shiftOf (sgT u) τ := by sorry
