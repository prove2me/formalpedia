-- Prove2me | Theorems.hex_c4.hex_52.Thm_P2M_GlobalTheory_Mem_Col2_DiaRep_mv_smul__62c065f92547
-- name    : P2M_GlobalTheory_Mem_Col2_DiaRep_mv_smul__62c065f92547
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:56:57.924654+00:00
-- url     : https://prove2.me/theorems/c45271eb-0222-531b-81f8-bc407133d98a
-- title:
--   P2 M Global Theory Mem Col2 Dia Rep mv smul  62c065f92547: P2 M Global Theory Mem Col2 Dia Rep mv smul  62c065f92547
-- statement:
--   The P2 M Global Theory Mem Col2 Dia Rep mv smul  62c065f92547 construction uses the P2 M Global Theory Mem Col2 Dia Rep mv smul  62c065f92547 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDiamondRepresentation.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDiamondRepresentation.lean#L39-L39

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_4a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DiaRep
set_option linter.unusedSectionVars false
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ)

theorem P2M_GlobalTheory_Mem_Col2_DiaRep_mv_smul__62c065f92547 (b : S.β) (d : S.D b) : S.mv b d • S.rp b (Quotient.mk _ d) = d := by sorry

alias «GlobalTheory».«Mem».«Col2».«DiaRep».«mv_smul'» := P2M_GlobalTheory_Mem_Col2_DiaRep_mv_smul__62c065f92547
