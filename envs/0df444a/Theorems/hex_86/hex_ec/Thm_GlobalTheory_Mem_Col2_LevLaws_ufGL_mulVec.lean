-- Prove2me | Theorems.hex_86.hex_ec.Thm_GlobalTheory_Mem_Col2_LevLaws_ufGL_mulVec
-- name    : GlobalTheory.Mem.Col2.LevLaws.ufGL_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:07.376139+00:00
-- url     : https://prove2.me/theorems/86ec2ca7-726f-5d4a-900a-c24a5de7cd90
-- title:
--   Lev Laws: uf GL mul Vec
-- statement:
--   The Lev Laws construction uses the uf GL mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMulMemSpan.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMulMemSpan.lean#L34-L36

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.LevLaws.ufGL_mulVec (γ : UF E n) (x : Sp E n) :
    Matrix.mulVec ((ufGL E n γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) x = γ.1 x := by sorry
