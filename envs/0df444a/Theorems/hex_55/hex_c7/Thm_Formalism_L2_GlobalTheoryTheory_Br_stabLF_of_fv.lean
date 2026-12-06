-- Prove2me | Theorems.hex_55.hex_c7.Thm_Formalism_L2_GlobalTheoryTheory_Br_stabLF_of_fv
-- name    : Formalism.L2.GlobalTheoryTheory.Br.stabLF_of_fv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T21:05:05.871174+00:00
-- url     : https://prove2.me/theorems/55c7c678-b6c4-5d0b-bd90-a726b24eb272
-- title:
--   Br: stab LF of fv
-- statement:
--   The Br construction uses the stab LF of fv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClassMapPropertiesOfSymmetricForms.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClassMapPropertiesOfSymmetricForms.lean#L29-L30

import Definitions.hex_4d.hex_a0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_PrVTensInt
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_d5.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_AdelicLocalLattice
import Definitions.hex_a8.hex_34.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapPropertiesOfSymmetricForms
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.stabLF_of_fv (Tf : FormsTiedSym D u Ch chOf) (hF : FvStab Tf) : StabLF Tf := by sorry
