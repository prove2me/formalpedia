-- Prove2me | Theorems.hex_bd.hex_7c.Thm_GlobalTheory_Mem_SJ_colNorm_of_nuTie
-- name    : GlobalTheory.Mem.SJ.colNorm_of_nuTie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:07:01.41136+00:00
-- url     : https://prove2.me/theorems/bd7c8919-5d63-516a-bcda-e63ece05002e
-- title:
--   SJ: col Norm of nu Tie
-- statement:
--   The SJ construction uses the col Norm of nu Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColNormExistsImNeZero.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColNormExistsImNeZero.lean#L25-L35

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_56.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeOfImNeZero
import Definitions.hex_67.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColNormExistsImNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ

theorem GlobalTheory.Mem.SJ.colNorm_of_nuTie : ∀ (D : D7) (Bs : DefBase D.what₂.LL) (A : DefAmb Bs) (X : CxData A) (fc : DefSub A → DefFace Bs) (s : Bool) (R : Read D X fc s) (cr : Crd A fc) (M : Seam R cr), R.NuTie → M.ColNorm := by sorry
