-- Prove2me | Theorems.hex_57.hex_22.Thm_GlobalTheory_Mem_SJ_chainTie_and_v0Onto
-- name    : GlobalTheory.Mem.SJ.chainTie_and_v0Onto
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:40.247323+00:00
-- url     : https://prove2.me/theorems/572251d5-3c11-5b45-bcf9-f0c5f4e510e6
-- title:
--   SJ: chain Tie and v0 Onto
-- statement:
--   The SJ construction uses the chain Tie and v0 Onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChainTieAndV0Onto.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChainTieAndV0Onto.lean#L10-L21

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_fb.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainTieAndV0Onto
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

theorem GlobalTheory.Mem.SJ.chainTie_and_v0Onto :
    ∀ (D : D7) (Bs : DefBase D.what₂.LL) (A : DefAmb Bs) (X : CxData A) (fc : DefSub A → DefFace Bs) (s : Bool)
      (R : Read D X fc s) (cr : Crd A fc) (M : Seam R cr), (R.DcPt → M.ChainTie) ∧ (R.ReadingFormsSpanGoodSubspace → M.GoodPartHasComplexCoordinates) := by sorry
