-- Prove2me | Theorems.hex_99.hex_a0.Thm_P2M_GlobalTheory_ThKLocSS_opStable_inf__29ff377fc5fe
-- name    : P2M_GlobalTheory_ThKLocSS_opStable_inf__29ff377fc5fe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:49:45.98041+00:00
-- url     : https://prove2.me/theorems/99a00ba7-9a7d-5784-bf28-d21a65fbb482
-- title:
--   P2 M Global Theory Th KLoc SS op Stable inf  29ff377fc5fe: P2 M Global Theory Th KLoc SS op Stable inf  29ff377fc5fe
-- statement:
--   The P2 M Global Theory Th KLoc SS op Stable inf  29ff377fc5fe construction uses the P2 M Global Theory Th KLoc SS op Stable inf  29ff377fc5fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableComplementInSocle.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableComplementInSocle.lean#L20-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThKLocSS
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem P2M_GlobalTheory_ThKLocSS_opStable_inf__29ff377fc5fe {T : Set (Module.End ℂ V)} {A B : Submodule ℂ V} (hA : OpStable T A) (hB : OpStable T B) :
    OpStable T (A ⊓ B) := by sorry

alias «GlobalTheory».«ThKLocSS».«opStable_inf'» := P2M_GlobalTheory_ThKLocSS_opStable_inf__29ff377fc5fe
