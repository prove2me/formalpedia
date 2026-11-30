-- Prove2me | Theorems.hex_b3.hex_c2.Thm_GroundTheory_BlockD_ThmBHecke_exists_basis_isIntegral
-- name    : GroundTheory.BlockD.ThmBHecke.exists_basis_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T09:34:58.159455+00:00
-- url     : https://prove2.me/theorems/b3c2df81-0b66-5135-8993-2824f2206d84
-- title:
--   Thm BHecke: exists basis is Integral
-- statement:
--   The Thm BHecke construction uses the exists basis is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/HeckeTensor.lean#L120-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/HeckeTensor.lean#L120-L129

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_bb.hex_41.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteTensor
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GroundTheory.BlockD.ThmBHecke.exists_basis_isIntegral :
    ∃ b : Module.Basis (Fin (Module.finrank F E)) F E, ∀ i, IsIntegral ℤ (b i) := by sorry
