-- Prove2me | Theorems.hex_ac.hex_64.Thm_GlobalTheory_Glob_open_and_linked_of_stronger_extension
-- name    : GlobalTheory.Glob.open_and_linked_of_stronger_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:59:10.375699+00:00
-- url     : https://prove2.me/theorems/ac647d7d-8941-5d21-91a3-84ed47077698
-- title:
--   Glob: open and linked of stronger extension
-- statement:
--   The Glob construction uses the open and linked of stronger extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OpenAndLinkedMonoExtension.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OpenAndLinkedMonoExtension.lean#L12-L17

import Mathlib
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DepthZeroSupport
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GKeyFin
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_87.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoreSlotConstructionMonoFewerCoresBothPasses
import Definitions.hex_14.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OpenAndLinkedMonoExtension
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory GlobalTheory.Glob

theorem GlobalTheory.Glob.open_and_linked_of_stronger_extension : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N N' : NExt hL) (S : SExt) (Γ : GeoP), (∀ K B f T w Z Wt p0 t nch n xd c, N' K B f T w Z Wt p0 t nch n xd c → Nonempty (N K B f T w Z Wt p0 t nch n xd c)) → (∀ H : ∀ 𝒜 : FamClass, RawSel Bundle 𝒜 → Prop, RL.At (prmR N S Γ) (fun Q L => Row Q L H) → RL.At (prmR N' S Γ) (fun Q L => Row Q L H)) ∧ (S0.Open0 (prmR N S Γ) → S0.Open0 (prmR N' S Γ)) := by sorry
