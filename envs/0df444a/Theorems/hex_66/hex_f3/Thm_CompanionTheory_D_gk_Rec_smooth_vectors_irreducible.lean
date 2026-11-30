-- Prove2me | Theorems.hex_66.hex_f3.Thm_CompanionTheory_D_gk_Rec_smooth_vectors_irreducible
-- name    : CompanionTheory.D.gk.Rec.smooth_vectors_irreducible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:10.47702+00:00
-- url     : https://prove2.me/theorems/66f3d2df-b836-5cc7-b612-3ebb552fb1b6
-- title:
--   Rec: smooth vectors irreducible
-- statement:
--   The Rec construction uses the smooth vectors irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/SmoothIrreducibility/SmoothVectorsIrreducible.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/SmoothIrreducibility/SmoothVectorsIrreducible.lean#L23-L57

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_cc.hex_63.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_SmoothIrreducibility_SmoothVectorsIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Rec
open CompanionTheory.D.Upq.Sm

theorem CompanionTheory.D.gk.Rec.smooth_vectors_irreducible : Formalism.L2.SG.BesselSplit.SmoothIrred := by sorry
