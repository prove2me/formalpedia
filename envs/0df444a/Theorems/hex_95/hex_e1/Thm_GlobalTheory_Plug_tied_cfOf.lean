-- Prove2me | Theorems.hex_95.hex_e1.Thm_GlobalTheory_Plug_tied_cfOf
-- name    : GlobalTheory.Plug.tied_cfOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:12:16.482316+00:00
-- url     : https://prove2.me/theorems/95e1dfcf-b373-5f28-be51-75b3d72f38b1
-- title:
--   Plug: tied cf Of
-- statement:
--   The Plug construction uses the tied cf Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CoreFrameCompatibleConstructedPoint.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CoreFrameCompatibleConstructedPoint.lean#L11-L19

import Mathlib
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_RunsAlong
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndexBoundCoefficientFieldOfExactSmallFieldStatement
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjGeneratorsMemFramePrimesTrueColumnsStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_17.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoreFrameCompatibleConstructedPoint
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Plug
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Plug

theorem GlobalTheory.Plug.tied_cfOf : GlobalTheory.NT.RayField → ∀ (𝒮 : Slots), CoreSlot 𝒮 → ∀ (K : Ctx) (p : WPt 𝒮 K), Tied p.O.ex.errX (cfOf p).J (cfOf p).C := by sorry
