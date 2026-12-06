-- Prove2me | Theorems.hex_6c.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_Br_isUnit_bZ_map
-- name    : Formalism.L2.GlobalTheoryTheory.Br.isUnit_bZ_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:20:10.454868+00:00
-- url     : https://prove2.me/theorems/6ce63dab-384a-50f6-91bc-93a89494bb66
-- title:
--   Br: is Unit b Z map
-- statement:
--   The Br construction uses the is Unit b Z map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/IsUnitBZMap.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/IsUnitBZMap.lean#L37-L41

import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitALMap
import Definitions.hex_bd.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitBZMap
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
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.isUnit_bZ_map (Tf : FormsTiedSym D u Ch chOf) (τ : D.what₂.Tau) :
    IsUnit ((bZ u Tf.til.z0).map (Formalism.L2.Forms.embT D τ)).det := by sorry
