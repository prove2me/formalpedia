-- Prove2me | Theorems.hex_d0.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_SplitCpt_cptPart_le_self__c88c15df2772
-- name    : P2M_GlobalTheory_CompanionTheory_SplitCpt_cptPart_le_self__c88c15df2772
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:40:31.040593+00:00
-- url     : https://prove2.me/theorems/d06ef580-f78b-5f71-b1c0-546301f9dfd7
-- title:
--   P2 M Global Theory Companion Theory Split Cpt cpt Part le self  c88c15df2772: P2 M Global Theory Companion Theory Split Cpt cpt Part le self  c88c15df2772
-- statement:
--   The P2 M Global Theory Companion Theory Split Cpt cpt Part le self  c88c15df2772 construction uses the P2 M Global Theory Companion Theory Split Cpt cpt Part le self  c88c15df2772 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapTwistCompactPartLe.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapTwistCompactPartLe.lean#L11-L14

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_0d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitCpt

theorem P2M_GlobalTheory_CompanionTheory_SplitCpt_cptPart_le_self__c88c15df2772 {G : Type} [Group G] [TopologicalSpace G] (T : Subgroup G) : cptPart T ≤ T := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitCpt».«cptPart_le_self'» := P2M_GlobalTheory_CompanionTheory_SplitCpt_cptPart_le_self__c88c15df2772
