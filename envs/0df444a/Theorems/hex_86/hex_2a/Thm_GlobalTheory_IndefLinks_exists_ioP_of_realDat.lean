-- Prove2me | Theorems.hex_86.hex_2a.Thm_GlobalTheory_IndefLinks_exists_ioP_of_realDat
-- name    : GlobalTheory.IndefLinks.exists_ioP_of_realDat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:03.036774+00:00
-- url     : https://prove2.me/theorems/862ab918-34a1-52cf-b054-0f02580075c1
-- title:
--   Indef Links: exists io P of real Dat
-- statement:
--   The Indef Links construction uses the exists io P of real Dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLowestKTypeCoeffSpaceFockMap.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLowestKTypeCoeffSpaceFockMap.lean#L8-L11

import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_d4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectorsStatement
import Definitions.hex_0b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLowestKTypeCoeffSpaceFockMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefLinks

theorem GlobalTheory.IndefLinks.exists_ioP_of_realDat : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.thP_ωP → R.thP_vP → R.ex_ioP := by sorry
