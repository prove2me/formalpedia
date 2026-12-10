-- Prove2me | Theorems.hex_a1.hex_c1.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_bc_val__e11ae8218052
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Br_bc_val__e11ae8218052
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:46:43.029622+00:00
-- url     : https://prove2.me/theorems/a1c19bcc-be7b-5275-bb32-245941d7eb03
-- title:
--   P2 M Formalism L2 Global Theory Theory Br bc val  e11ae8218052: P2 M Formalism L2 Global Theory Theory Br bc val  e11ae8218052
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Br bc val  e11ae8218052 construction uses the P2 M Formalism L2 Global Theory Theory Br bc val  e11ae8218052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClsCrdEqGlob.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClsCrdEqGlob.lean#L47-L48

import Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
import Definitions.hex_a8.hex_34.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapPropertiesOfSymmetricForms
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map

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
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem P2M_Formalism_L2_GlobalTheoryTheory_Br_bc_val__e11ae8218052 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : GL (Fin n) A) :
    ((bc φ g : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = (g : Matrix (Fin n) (Fin n) A).map φ := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Br».«bc_val'» := P2M_Formalism_L2_GlobalTheoryTheory_Br_bc_val__e11ae8218052
