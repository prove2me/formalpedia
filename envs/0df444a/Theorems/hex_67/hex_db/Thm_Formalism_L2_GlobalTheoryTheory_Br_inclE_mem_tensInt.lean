-- Prove2me | Theorems.hex_67.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_Br_inclE_mem_tensInt
-- name    : Formalism.L2.GlobalTheoryTheory.Br.inclE_mem_tensInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:22:09.586521+00:00
-- url     : https://prove2.me/theorems/67dbc982-7038-4ea4-93a7-2f376dda4426
-- title:
--   Br: incl E mem tens Int
-- statement:
--   The Br construction uses the incl E mem tens Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/InclEMemTensInt.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/InclEMemTensInt.lean#L84-L86

import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_de.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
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
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] (S₂ : Subring R)
variable {R S₂}

theorem Formalism.L2.GlobalTheoryTheory.Br.inclE_mem_tensInt (e : 𝓞 E) :
    inclE (F := F) R (algebraMap (𝓞 E) E e) ∈ tensInt (F := F) R (intOE E) S₂ := by sorry
