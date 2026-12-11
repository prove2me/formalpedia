-- Prove2me | Theorems.hex_62.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_Br_stabiliser_bijective_holds
-- name    : Formalism.L2.GlobalTheoryTheory.Br.stabiliser_bijective_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:25:16.274674+00:00
-- url     : https://prove2.me/theorems/620a3ae5-ac1b-5607-bd37-154fd0822464
-- title:
--   Br: stabiliser bijective holds
-- statement:
--   The Br construction uses the stabiliser bijective holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/SymmetricClausesOfFormsNorm.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/SymmetricClausesOfFormsNorm.lean#L36-L37

import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_ae.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfSelfDual
import Definitions.hex_4c.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SymmetricClausesOfFormsNorm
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain

theorem Formalism.L2.GlobalTheoryTheory.Br.stabiliser_bijective_holds : StabiliserMapBijective := by sorry
