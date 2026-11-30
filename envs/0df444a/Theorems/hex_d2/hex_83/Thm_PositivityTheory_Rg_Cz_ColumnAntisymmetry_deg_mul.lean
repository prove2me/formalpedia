-- Prove2me | Theorems.hex_d2.hex_83.Thm_PositivityTheory_Rg_Cz_ColumnAntisymmetry_deg_mul
-- name    : PositivityTheory.Rg.Cz.ColumnAntisymmetry.deg_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:49:08.928915+00:00
-- url     : https://prove2.me/theorems/d283ad64-8acf-4b75-9e39-830c705624d3
-- title:
--   Column Antisymmetry: deg mul
-- statement:
--   The Column Antisymmetry construction uses the deg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/PColAntiA.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/PColAntiA.lean#L27-L34

import Definitions.hex_50.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PColAntiB
import Definitions.hex_9b.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PColAntiA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open PositivityTheory.Rg.Cz.ColumnAntisymmetry
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
variable {m : ℕ} {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.Rg.Cz.ColumnAntisymmetry.deg_mul {d d' : ℕ} {g h : Module.End ℂ (TV n M (Fin m))} (hg : Deg E d g) (hh : Deg E d' h) :
    Deg E (d + d') (g * h) := by sorry
