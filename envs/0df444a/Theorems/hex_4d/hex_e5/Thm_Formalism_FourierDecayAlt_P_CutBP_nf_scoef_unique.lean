-- Prove2me | Theorems.hex_4d.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_scoef_unique
-- name    : Formalism.FourierDecayAlt.P.CutBP.nf_scoef_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:59:14.528641+00:00
-- url     : https://prove2.me/theorems/4de59c45-f7d8-5264-857e-0a9ee1a8519b
-- title:
--   Cut BP: nf scoef unique
-- statement:
--   The Cut BP construction uses the nf scoef unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreNExt.lean#L51-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreNExt.lean#L51-L89

import Definitions.hex_50.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomCore
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_1a.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomVMul
import Definitions.hex_7e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNExt
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.nf_scoef_unique (p : KB.Pl P Wp Wq) (w : List C.Letter) (e : Wd.Ix (Fin w.length)) {Q Q' : ℕ}
    {L : Fin (Q + 1) → B.DiffOp P.k P.r Wp Wq} {L' : Fin (Q' + 1) → B.DiffOp P.k P.r Wp Wq}
    (hS : IsSCoef p w e Q L) (hS' : IsSCoef p w e Q' L') (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (hF : B.CkOn ⊤ (B.GV P.k P.r) F) (g : B.Mat P.k P.r) (hg : g ∈ C6.domL p.T.base ∅) (qq : Fin (Q + 1)) :
    B.opApply (L qq) F g = if h : (qq : ℕ) ≤ Q' then B.opApply (L' ⟨qq, by omega⟩) F g else 0 := by sorry
