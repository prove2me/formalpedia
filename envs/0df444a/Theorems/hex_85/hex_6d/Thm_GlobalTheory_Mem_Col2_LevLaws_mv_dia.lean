-- Prove2me | Theorems.hex_85.hex_6d.Thm_GlobalTheory_Mem_Col2_LevLaws_mv_dia
-- name    : GlobalTheory.Mem.Col2.LevLaws.mv_dia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:54:56.240982+00:00
-- url     : https://prove2.me/theorems/856deeb5-e0fd-5771-9949-9c590557d496
-- title:
--   Lev Laws: mv dia
-- statement:
--   The Lev Laws construction uses the mv dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMulMemSpan.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMulMemSpan.lean#L42-L44

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevLaws
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem GlobalTheory.Mem.Col2.LevLaws.mv_dia {y : Ys X n} (p : PtY ST SG Q y) (c : DiaG X.E ST) :
    p.mv (DecoSet.dia c p.1.1.deco) =
      ⟨(⟨(DecoSet.dia c p.1.1.deco, p.1.1.1.2), p.1.1.2⟩, p.1.2), p.2⟩ := by sorry
