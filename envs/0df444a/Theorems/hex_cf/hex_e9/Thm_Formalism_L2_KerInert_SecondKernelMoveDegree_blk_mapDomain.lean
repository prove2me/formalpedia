-- Prove2me | Theorems.hex_cf.hex_e9.Thm_Formalism_L2_KerInert_SecondKernelMoveDegree_blk_mapDomain
-- name    : Formalism.L2.KerInert.SecondKernelMoveDegree.blk_mapDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:01:14.845321+00:00
-- url     : https://prove2.me/theorems/cfe9cf30-e3af-5bc7-8dd0-59375e2e358d
-- title:
--   Second Kernel Move Degree: blk map Domain
-- statement:
--   The Second Kernel Move Degree construction uses the blk map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelMoveDegree.lean#L237-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelMoveDegree.lean#L237-L245

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_01.hex_9d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelMoveDegree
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelMoveDegree
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelHermitian

theorem Formalism.L2.KerInert.SecondKernelMoveDegree.blk_mapDomain {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
    (j : ℕ) (hN : RankTie X D j) (α : GL3Theta.Idx D (D.R.N j) (D.R.N (j + 1)) →₀ ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    ∑ a, ∑ b, (α.mapDomain (eIdx X D pos j hN)) ⟨v, (s, a, b)⟩ = ∑ a', ∑ b', α (pos ⟨v, s⟩, b', a') := by sorry
