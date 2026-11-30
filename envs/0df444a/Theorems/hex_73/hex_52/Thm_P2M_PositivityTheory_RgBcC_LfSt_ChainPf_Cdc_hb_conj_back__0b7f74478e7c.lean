-- Prove2me | Theorems.hex_73.hex_52.Thm_P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_hb_conj_back__0b7f74478e7c
-- name    : P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_hb_conj_back__0b7f74478e7c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:17.40044+00:00
-- url     : https://prove2.me/theorems/735290fb-117f-575f-b5c7-dbc13899007f
-- title:
--   P2 M Positivity Theory Rg Bc C Lf St Chain Pf Cdc hb conj back  0b7f74478e7c: P2 M Positivity Theory Rg Bc C Lf St Chain Pf Cdc hb conj back  0b7f74478e7c
-- statement:
--   The P2 M Positivity Theory Rg Bc C Lf St Chain Pf Cdc hb conj back  0b7f74478e7c construction uses the P2 M Positivity Theory Rg Bc C Lf St Chain Pf Cdc hb conj back  0b7f74478e7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ChainOfCdcC.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ChainOfCdcC.lean#L21-L24

import Definitions.hex_c5.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCdcB
import Definitions.hex_f4.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCdcC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.ChainPf PositivityTheory.RgBcC.LfSt.ChainPf.Cdc
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_hb_conj_back__0b7f74478e7c (k : Matrix.unitaryGroup (Fin n) ℂ) (X : Mat n) :
    (k.1)ᴴ * (k.1 * X * (k.1)ᴴ) * k.1 = X := by sorry

alias «PositivityTheory».«RgBcC».«LfSt».«ChainPf».«Cdc».«hb_conj_back'» := P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_hb_conj_back__0b7f74478e7c
