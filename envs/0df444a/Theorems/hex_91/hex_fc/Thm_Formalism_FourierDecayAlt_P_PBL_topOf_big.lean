-- Prove2me | Theorems.hex_91.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBL_topOf_big
-- name    : Formalism.FourierDecayAlt.P.PBL.topOf_big
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:15.510279+00:00
-- url     : https://prove2.me/theorems/91fcf8fb-ad07-516e-9aee-7e77f4c45371
-- title:
--   PBL: top Of big
-- statement:
--   The PBL construction uses the top Of big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L72-L88

import Definitions.hex_59.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CWConsPlus
import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3c.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtEntryAppendStart
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}

theorem Formalism.FourierDecayAlt.P.PBL.topOf_big (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter)
    (H H' : C.LPt) (s : ℕ) (t t' : ℂ) (hs : 2 ≤ s) (hH : D.ptSize H + s = P.r + 1) (hH' : D.ptSize H' + s = P.r + 1) :
    Top.topOf P p.l0 p.T p.ν' p.m₀ p.Θ p.TP F w (H ++ [(s, t)]) (H' ++ [(s, t')]) =
      ∑ e : Wd.Ix (Fin w.length), ∑ ρ : M.Ty P,
        ((Real.sqrt (Top.cW P p.l0 w e ρ).re * Real.sqrt (Top.cW P p.l0 w e ρ).re : ℝ) : ℂ) *
          B.hsInner ((p.TP.E ρ).comp (D.vecV p.T.base p.ν' p.m₀ (p.Θ.Θ w e F) (H ++ [(s, t)])))
            ((p.TP.E ρ).comp (D.vecV p.T.base p.ν' p.m₀ (p.Θ.Θ w e F) (H' ++ [(s, t')]))) := by sorry
