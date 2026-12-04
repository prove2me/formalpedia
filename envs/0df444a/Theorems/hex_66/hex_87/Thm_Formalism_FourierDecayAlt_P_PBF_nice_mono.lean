-- Prove2me | Theorems.hex_66.hex_87.Thm_Formalism_FourierDecayAlt_P_PBF_nice_mono
-- name    : Formalism.FourierDecayAlt.P.PBF.nice_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:45.458215+00:00
-- url     : https://prove2.me/theorems/6687591d-013b-5d5b-b1b9-81335047c09a
-- title:
--   PBF: nice mono
-- statement:
--   The PBF construction uses the nice mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SizeStandardCompact.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SizeStandardCompact.lean#L12-L15

import Definitions.hex_16.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PicMemUclsC
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_e6.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeStandardCompact
import Theorems.hex_ca.hex_75.Thm_Formalism_FourierDecayAlt_P_TLB_nice_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBF.nice_mono {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] {Bs : B.RealPlaceData k r Wp Wq} {F : B.Mat k r → (Wq →L[ℂ] Wp)} {ε ε' : ℝ}
    (h : JC.NiceCoef Bs ε F) (hle : ε' ≤ ε) : JC.NiceCoef Bs ε' F := by sorry
