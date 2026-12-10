-- Prove2me | Theorems.hex_73.hex_8b.Thm_P2M_GlobalTheory_SchrFixFin_nonarch_pi__a3ef0d45a4ec
-- name    : P2M_GlobalTheory_SchrFixFin_nonarch_pi__a3ef0d45a4ec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:34:51.377572+00:00
-- url     : https://prove2.me/theorems/738b126a-a4e4-5f20-bff6-97aece8a0c68
-- title:
--   P2 M Global Theory Schr Fix Fin nonarch pi  a3ef0d45a4ec: P2 M Global Theory Schr Fix Fin nonarch pi  a3ef0d45a4ec
-- statement:
--   The P2 M Global Theory Schr Fix Fin nonarch pi  a3ef0d45a4ec construction uses the P2 M Global Theory Schr Fix Fin nonarch pi  a3ef0d45a4ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupsSchroedingerFixContinuousChar.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupsSchroedingerFixContinuousChar.lean#L26-L33

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_e9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupAddCharDotProductTrivialOnCompactStatement
import Definitions.hex_61.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixContinuousChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrFixFin
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_SchrFixFin_nonarch_pi__a3ef0d45a4ec {ι : Type} {G : ι → Type} [∀ i, AddGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, NonarchimedeanAddGroup (G i)] : NonarchimedeanAddGroup (∀ i, G i) := by sorry

alias «GlobalTheory».«SchrFixFin».«nonarch_pi'» := P2M_GlobalTheory_SchrFixFin_nonarch_pi__a3ef0d45a4ec
