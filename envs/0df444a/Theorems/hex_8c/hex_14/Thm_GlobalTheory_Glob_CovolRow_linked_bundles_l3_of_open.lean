-- Prove2me | Theorems.hex_8c.hex_14.Thm_GlobalTheory_Glob_CovolRow_linked_bundles_l3_of_open
-- name    : GlobalTheory.Glob.CovolRow.linked_bundles_l3_of_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:10:53.901543+00:00
-- url     : https://prove2.me/theorems/8c14f09a-aee6-50dc-98a9-ed0e2ae0c783
-- title:
--   Covol Row: linked bundles l3 of open
-- statement:
--   The Covol Row construction uses the linked bundles l3 of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OpenImpliesL3AtLinkedBundles.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OpenImpliesL3AtLinkedBundles.lean#L15-L30

import Mathlib
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DepthZeroSupport
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GKeyFin
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumDivisorAllStatement
import Definitions.hex_8f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualL3OfCovolumeTied
import Definitions.hex_57.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualRowsOfClassSums
import Definitions.hex_2d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowOfCovolumeOntoGrid
import Definitions.hex_b5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OpenImpliesL3AtLinkedBundles
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.CovolRow

theorem GlobalTheory.Glob.CovolRow.linked_bundles_l3_of_open : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.CasselmanWallach → GlobalTheory.NT.RayField → GlobalTheory.CovTop.CovolX → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP), (∀ K B f T w Z Wt p0 t nch n xd c, N K B f T w Z Wt p0 t nch n xd c → Nonempty (GlobalTheory.HeightCounting.Up.NEb hL K B f T w Z Wt p0 t nch n xd c)) → S0.Open0 (prmR N S Γ) → RL.At (prmR N S Γ) S0.CovolumeBound' := by sorry
