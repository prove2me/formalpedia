-- Prove2me | Theorems.hex_96.hex_6e.Thm_GlobalTheory_Mem_Col2_laws_all
-- name    : GlobalTheory.Mem.Col2.laws_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:08:16.148986+00:00
-- url     : https://prove2.me/theorems/966ec722-2902-5c8e-9c88-d3e4d300c897
-- title:
--   Col2: laws all
-- statement:
--   The Col2 construction uses the laws all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsAll.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsAll.lean#L20-L37

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_88.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyLawBasisStatement
import Definitions.hex_9c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLatticeSpanAtPlaceStatement
import Definitions.hex_92.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentationStatement
import Definitions.hex_fe.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesIntegralFormsStatement
import Definitions.hex_63.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexFormsStatement
import Definitions.hex_95.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyFamOkStatement
import Definitions.hex_30.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbeddingStatement
import Definitions.hex_a3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexFormsFiniteDimensionalStatement
import Definitions.hex_37.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFockStatement
import Definitions.hex_83.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkStatement
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsAll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem GlobalTheory.Mem.Col2.laws_all : ∀ {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks} (I : ChainIn E K ι R) (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ) (hc : ι → HCParam R), FOk emb σ → ∀ (hI : I.Ok), J.Ok → ∀ (Q : PerIn I) (hQ : Q.Ok) (Pl : Rows.Places K), J.Laws emb σ hc ∧ FmLaws J Q emb σ hc Pl hI hQ := by sorry
