-- Prove2me | Theorems.hex_c7.hex_42.Thm_Formalism_MainStatements_NFTie_dH_sq_le
-- name    : Formalism.MainStatements.NFTie.dH_sq_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:48:09.547705+00:00
-- url     : https://prove2.me/theorems/c7426681-e0af-5df7-920c-a0d3eeb3f08c
-- title:
--   NFTie: d H sq le
-- statement:
--   The NFTie construction uses the d H sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/StepCpt.lean#L74-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/StepCpt.lean#L74-L91

import Definitions.hex_c7.hex_94.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_HsVecProjLe
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP.Gauge
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.MainStatements.NFTie.dH_sq_le (p : KB.Pl P Wp Wq) (w : List C.Letter) (a : Wd.Ix (Fin w.length)) (ρ : M.Ty P)
    (c : Fin (P.r + 1) → ℂ) (hG : 0 < TBB.Gp p (TBB.bigPt P.r c)) :
    Top.dH P p.l0 (TBB.TTp p) w (TBB.bigPt P.r c) a ρ ^ 2 ≤
      (∑ ρ' : M.Ty P, |(Top.cW P p.l0 w a ρ').re|) *
        (Complex.normSq ((∏ l : Fin P.r, c l.castSucc) * c (Fin.last P.r)) / TBB.Gp p (TBB.bigPt P.r c)) ^ w.length := by sorry
