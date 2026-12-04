-- Prove2me | Theorems.hex_b1.hex_e9.Thm_GlobalTheory_LocBasisSnoc_blk_mulVec_castSucc
-- name    : GlobalTheory.LocBasisSnoc.blk_mulVec_castSucc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:07:25.684151+00:00
-- url     : https://prove2.me/theorems/b1e9d3aa-15e1-5c6f-9af2-6f150e423122
-- title:
--   Loc Basis Snoc: blk mul Vec cast Succ
-- statement:
--   The Loc Basis Snoc construction uses the blk mul Vec cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLocalBasisSnocOfLocalBasis.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLocalBasisSnocOfLocalBasis.lean#L18-L20

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_8c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalBasisSnocOfLocalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
noncomputable section
open GlobalTheory GlobalTheory.LocBasisSnoc
variable {E : Type} [Field E] {n : ℕ}

theorem GlobalTheory.LocBasisSnoc.blk_mulVec_castSucc (A : Matrix (Fin n) (Fin n) E) (c : E) (x : Fin (n + 1) → E) (i : Fin n) :
    (blk A c *ᵥ x) i.castSucc = (A *ᵥ Fin.init x) i := by sorry
