-- Prove2me | Theorems.hex_b1.hex_69.Thm_Formalism_L2_KerInert_SecondKernelHermitian_subBG_diag
-- name    : Formalism.L2.KerInert.SecondKernelHermitian.subBG_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:45:25.876362+00:00
-- url     : https://prove2.me/theorems/b169d941-cd55-5e3b-b0c3-7e053d7cea20
-- title:
--   Second Kernel Hermitian: sub BG diag
-- statement:
--   The Second Kernel Hermitian construction uses the sub BG diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K2Hermitian.lean#L180-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K2Hermitian.lean#L180-L196

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelHermitian
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3

theorem Formalism.L2.KerInert.SecondKernelHermitian.subBG_diag {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7} (E : Formalism.L2.G.Pend.CEmb X.G)
    (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : Formalism.L2.PairingIndexBounds.F.FData X D) (j : ℕ) (La : X.Lt j)
    (La' : X.Lt (j + 1)) (w : Σ v : X.Pl, Fin (X.G.P.n' v)) (b1 b2 : Fin ((X.Pj (j + 1)).m + 1))
    (a1 a2 : Fin ((X.Pj j).m + 1)) :
    Formalism.L2.PairingIndexBounds.F.subBG E pos fd j La La' (pos w, b1, a1) (pos w, b2, a2) =
      if IsOddPos w.2 then
        Formalism.L2.PairingIndexBounds.F.twG X E w.1 w.2 (fd.frM j La w.1 a1 a2) *
          Formalism.L2.PairingIndexBounds.F.twG X E w.1 w.2 ((fd.frM (j + 1) La' w.1)⁻¹ b2 b1)
      else
        Formalism.L2.PairingIndexBounds.F.twG X E w.1 w.2 (fd.frM (j + 1) La' w.1 b1 b2) *
          Formalism.L2.PairingIndexBounds.F.twG X E w.1 w.2 ((fd.frM j La w.1)⁻¹ a2 a1) := by sorry
