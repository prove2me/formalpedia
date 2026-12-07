-- Prove2me | Theorems.hex_d0.hex_74.Thm_GlobalTheory_T_thetaChainCuspSpaceFiniteDim_of_harishChandra
-- name    : GlobalTheory.T.thetaChainCuspSpaceFiniteDim_of_harishChandra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:35:05.833822+00:00
-- url     : https://prove2.me/theorems/d074376d-c7ac-569a-b89e-9e24cc86e5a1
-- title:
--   T: theta Chain Cusp Space Finite Dim of harish Chandra
-- statement:
--   The T construction uses the theta Chain Cusp Space Finite Dim of harish Chandra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainCuspSpaceFiniteDimOfHarishChandraStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainCuspSpaceFiniteDimOfHarishChandraStatement.lean#L12-L13

import Mathlib
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCuspSpaceFiniteDimOfHarishChandra
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_9e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCuspSpaceFiniteDimOfHarishChandraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaChainCuspSpaceFiniteDim_of_harishChandra : GlobalTheory.Published.HarishChandraFinite → ∀ D : D7, LevFacts D → FinDim D := by sorry
