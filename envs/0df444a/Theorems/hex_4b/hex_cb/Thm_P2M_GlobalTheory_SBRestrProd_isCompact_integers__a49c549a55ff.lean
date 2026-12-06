-- Prove2me | Theorems.hex_4b.hex_cb.Thm_P2M_GlobalTheory_SBRestrProd_isCompact_integers__a49c549a55ff
-- name    : P2M_GlobalTheory_SBRestrProd_isCompact_integers__a49c549a55ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:49:41.549567+00:00
-- url     : https://prove2.me/theorems/4bcb28ba-14db-57e7-9508-9c8fcd4e0bd3
-- title:
--   P2 M Global Theory SBRestr Prod is Compact integers  a49c549a55ff: P2 M Global Theory SBRestr Prod is Compact integers  a49c549a55ff
-- statement:
--   The P2 M Global Theory SBRestr Prod is Compact integers  a49c549a55ff construction uses the P2 M Global Theory SBRestr Prod is Compact integers  a49c549a55ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFunctionFactorizableSum.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFunctionFactorizableSum.lean#L81-L82

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.SBRestrProd
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_SBRestrProd_isCompact_integers__a49c549a55ff (v : Pl F) : IsCompact (v.adicCompletionIntegers F : Set (Fv F v)) := by sorry

alias «GlobalTheory».«SBRestrProd».«isCompact_integers'» := P2M_GlobalTheory_SBRestrProd_isCompact_integers__a49c549a55ff
