-- Prove2me | Theorems.hex_8b.hex_47.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_mul__11adf7a2fe68
-- name    : P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_mul__11adf7a2fe68
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:38.031276+00:00
-- url     : https://prove2.me/theorems/8b47a345-48a2-567c-b52d-682c7bf156b9
-- title:
--   P2 M Formalism Fourier Decay Alt P Normal Form Relations sc mul  11adf7a2fe68: P2 M Formalism Fourier Decay Alt P Normal Form Relations sc mul  11adf7a2fe68
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Normal Form Relations sc mul  11adf7a2fe68 construction uses the P2 M Formalism Fourier Decay Alt P Normal Form Relations sc mul  11adf7a2fe68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L71-L72

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}

theorem P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_mul__11adf7a2fe68 (x y : (MA.DQ P).Pr) : MA.sc P (MA.DQ P) (x * y) = MA.sc P (MA.DQ P) x * MA.sc P (MA.DQ P) y := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NormalFormRelations».«sc_mul'» := P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_mul__11adf7a2fe68
