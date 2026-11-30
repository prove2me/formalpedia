-- Prove2me | Theorems.hex_c0.hex_3a.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_Nc_eq__1d8dc6359ac4
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_Nc_eq__1d8dc6359ac4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:31.075921+00:00
-- url     : https://prove2.me/theorems/c03a7742-12f3-41f4-961c-736a29d46e11
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec Nc eq  1d8dc6359ac4: P2 M Formalism L2 Global Theory Theory Fam Rec Nc eq  1d8dc6359ac4
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec Nc eq  1d8dc6359ac4 construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec Nc eq  1d8dc6359ac4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1357-L1362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1357-L1362

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} (M : Lnk.Mod Fm x) (hx : Fm.x1 < x)
include hx

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_Nc_eq__1d8dc6359ac4 : (Fm.L x M.i0).Nc = (M.T2.card : ℝ) * ((Fm.D x M.i0).R.k : ℝ) * bTx x eps * x ^ eps
    / ((Fintype.card M.e.A : ℝ) * ((Fintype.card M.e.A : ℝ) * x ^ (-eps))) := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«Nc_eq'» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_Nc_eq__1d8dc6359ac4
