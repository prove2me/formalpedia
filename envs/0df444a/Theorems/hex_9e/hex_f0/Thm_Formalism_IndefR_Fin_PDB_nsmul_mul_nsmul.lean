-- Prove2me | Theorems.hex_9e.hex_f0.Thm_Formalism_IndefR_Fin_PDB_nsmul_mul_nsmul
-- name    : Formalism.IndefR.Fin.PDB.nsmul_mul_nsmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:05:56.503871+00:00
-- url     : https://prove2.me/theorems/9ef0ffe7-5d3d-5f4b-b80e-ec732972b21c
-- title:
--   PDB: nsmul mul nsmul
-- statement:
--   The PDB construction uses the nsmul mul nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsNatIntFMat.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsNatIntFMat.lean#L76-L78

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5c.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatIntFMat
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

theorem Formalism.IndefR.Fin.PDB.nsmul_mul_nsmul {R : Type*} [CommRing R] {m n p : Type*} [Fintype n] (a b : ℕ) (A : Matrix m n R)
    (B : Matrix n p R) : (a • A) * (b • B) = (a * b) • (A * B) := by sorry
