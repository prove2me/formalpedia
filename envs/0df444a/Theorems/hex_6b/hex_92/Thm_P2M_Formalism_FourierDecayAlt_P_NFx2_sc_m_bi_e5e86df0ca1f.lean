-- Prove2me | Theorems.hex_6b.hex_92.Thm_P2M_Formalism_FourierDecayAlt_P_NFx2_sc_m_bi_e5e86df0ca1f
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx2_sc_m_bi_e5e86df0ca1f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T13:06:07.788806+00:00
-- url     : https://prove2.me/theorems/6b92603a-b9c1-5778-b8b1-f405cf87dc92
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx2 sc m bi e5e86df0ca1f: P2 M Formalism Fourier Decay Alt P NFx2 sc m bi e5e86df0ca1f
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx2 sc m bi e5e86df0ca1f construction uses the P2 M Formalism Fourier Decay Alt P NFx2 sc m bi e5e86df0ca1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConnectionRaisingConstantEq.lean#L1428-L1428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConnectionRaisingConstantEq.lean#L1428-L1428

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable (L0 : PreLevel A P.r)

theorem P2M_Formalism_FourierDecayAlt_P_NFx2_sc_m_bi_e5e86df0ca1f : L0.ζbi ∈ L0.fns := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx2».«sc_mζbi» := P2M_Formalism_FourierDecayAlt_P_NFx2_sc_m_bi_e5e86df0ca1f
