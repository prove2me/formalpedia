-- Prove2me | Theorems.hex_49.hex_f8.Thm_P2M_Formalism_MainNotions_BridgeLemma__card_stabilizer_smul_eq_3f7f7c84d526
-- name    : P2M_Formalism_MainNotions_BridgeLemma__card_stabilizer_smul_eq_3f7f7c84d526
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:58:40.782341+00:00
-- url     : https://prove2.me/theorems/49f8b70e-d1d5-584d-b833-6e2995279c30
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  card stabilizer smul eq 3f7f7c84d526: P2 M Formalism Main Notions Bridge Lemma  card stabilizer smul eq 3f7f7c84d526
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  card stabilizer smul eq 3f7f7c84d526 construction uses the P2 M Formalism Main Notions Bridge Lemma  card stabilizer smul eq 3f7f7c84d526 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/CardOrbitMulCardStabilizer.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/CardOrbitMulCardStabilizer.lean#L25-L27

import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open MulAction
variable {Γ 𝒳 𝒴 : Type} [Group Γ] [MulAction Γ 𝒳] [MulAction Γ 𝒴]

theorem P2M_Formalism_MainNotions_BridgeLemma__card_stabilizer_smul_eq_3f7f7c84d526 (g : Γ) (y : 𝒳) :
    Nat.card (stabilizer Γ (g • y)) = Nat.card (stabilizer Γ y) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«card_stabilizer_smul_eq» := P2M_Formalism_MainNotions_BridgeLemma__card_stabilizer_smul_eq_3f7f7c84d526
