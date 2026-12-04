-- Prove2me | Theorems.hex_70.hex_e8.Thm_Formalism_L2_GlobalTheoryTheory_Br_gramN_posDef_at
-- name    : Formalism.L2.GlobalTheoryTheory.Br.gramN_posDef_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:32:14.916948+00:00
-- url     : https://prove2.me/theorems/70e84bfa-5662-5702-be19-c568cdb2f374
-- title:
--   Br: gram N pos Def at
-- statement:
--   The Br construction uses the gram N pos Def at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfClasses.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfClasses.lean#L23-L39

import Definitions.hex_8b.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClassesFrames
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_25.hex_9e.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClasses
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.Br.gramN_posDef_at {Ch : ℕ → Type} {u : D.what₂.Word} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (Tf : FormsTiedSym D u Ch chOf)
    (ι : D.host.E →+* ℂ) : ((gramN D D.R.m le_rfl).map ι).PosDef := by sorry
