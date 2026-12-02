-- Prove2me | Theorems.hex_bf.hex_72.Thm_P2M_Formalism_IndefR_Fin_PDB_nsmul_add__d3333bddd8bd
-- name    : P2M_Formalism_IndefR_Fin_PDB_nsmul_add__d3333bddd8bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:37:41.602178+00:00
-- url     : https://prove2.me/theorems/bf727864-31df-4e43-a2e9-70bc676b80b8
-- title:
--   P2 M Formalism Indef R Fin PDB nsmul add  d3333bddd8bd: P2 M Formalism Indef R Fin PDB nsmul add  d3333bddd8bd
-- statement:
--   The P2 M Formalism Indef R Fin PDB nsmul add  d3333bddd8bd construction uses the P2 M Formalism Indef R Fin PDB nsmul add  d3333bddd8bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualBIv.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualBIv.lean#L18-L19

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBIv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_PDB_nsmul_add__d3333bddd8bd {M : Type*} [AddCommGroup M] (n : ℕ) (a b : M) : n • (a + b) = n • a + n • b := by sorry

alias «Formalism».«IndefR».«Fin».«PDB».«nsmul_add'» := P2M_Formalism_IndefR_Fin_PDB_nsmul_add__d3333bddd8bd
