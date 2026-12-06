-- Prove2me | Theorems.hex_d0.hex_23.Thm_P2M_GlobalTheory_LeviBlockExponentLocal_toSubmodule_bot__e8d22eb68cf8
-- name    : P2M_GlobalTheory_LeviBlockExponentLocal_toSubmodule_bot__e8d22eb68cf8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:09.188196+00:00
-- url     : https://prove2.me/theorems/d023cc3b-03f5-5ac7-8d1f-a337d66919ee
-- title:
--   P2 M Global Theory Levi Block Exponent Local to Submodule bot  e8d22eb68cf8: P2 M Global Theory Levi Block Exponent Local to Submodule bot  e8d22eb68cf8
-- statement:
--   The P2 M Global Theory Levi Block Exponent Local to Submodule bot  e8d22eb68cf8 construction uses the P2 M Global Theory Levi Block Exponent Local to Submodule bot  e8d22eb68cf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L32-L33

import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep
open GlobalTheory GlobalTheory.LeviBlockExponentLocal

theorem P2M_GlobalTheory_LeviBlockExponentLocal_toSubmodule_bot__e8d22eb68cf8 {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := by sorry

alias «GlobalTheory».«LeviBlockExponentLocal».«toSubmodule_bot'» := P2M_GlobalTheory_LeviBlockExponentLocal_toSubmodule_bot__e8d22eb68cf8
