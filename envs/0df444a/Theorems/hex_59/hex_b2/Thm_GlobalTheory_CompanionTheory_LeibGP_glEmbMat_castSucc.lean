-- Prove2me | Theorems.hex_59.hex_b2.Thm_GlobalTheory_CompanionTheory_LeibGP_glEmbMat_castSucc
-- name    : GlobalTheory.CompanionTheory.LeibGP.glEmbMat_castSucc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:24:14.29711+00:00
-- url     : https://prove2.me/theorems/59b22893-15f6-5252-a4f3-f778f09c5c83
-- title:
--   Leib GP: gl Emb Mat cast Succ
-- statement:
--   The Leib GP construction uses the gl Emb Mat cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GpProjLeviFormula.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GpProjLeviFormula.lean#L32-L34

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_b4.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjLeviFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibGP
variable (k : Type) [Field k]

theorem GlobalTheory.CompanionTheory.LeibGP.glEmbMat_castSucc (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (a b : Fin n) :
    glEmbMat k n A (Fin.castSucc a) (Fin.castSucc b) = A a b := by sorry
