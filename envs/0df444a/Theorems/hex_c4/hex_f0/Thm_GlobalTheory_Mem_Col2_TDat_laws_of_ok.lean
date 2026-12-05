-- Prove2me | Theorems.hex_c4.hex_f0.Thm_GlobalTheory_Mem_Col2_TDat_laws_of_ok
-- name    : GlobalTheory.Mem.Col2.TDat.laws_of_ok
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:48:33.650514+00:00
-- url     : https://prove2.me/theorems/c4f03f8e-2b7d-5c1d-a23b-189659dc726a
-- title:
--   TDat: laws of ok
-- statement:
--   The TDat construction uses the laws of ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsOfOkAlt.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsOfOkAlt.lean#L14-L21

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_ff.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLevelStructureDataRanksModPrimeStatement
import Definitions.hex_aa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLawsStatement
import Definitions.hex_45.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondActionOnHermitianChartClassesStatement
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClassStatement
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
set_option maxHeartbeats 1600000

theorem GlobalTheory.Mem.Col2.TDat.laws_of_ok : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
    {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T → A.Laws T := by sorry
