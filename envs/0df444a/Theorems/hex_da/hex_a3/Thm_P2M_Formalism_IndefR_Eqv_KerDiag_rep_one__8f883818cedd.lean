-- Prove2me | Theorems.hex_da.hex_a3.Thm_P2M_Formalism_IndefR_Eqv_KerDiag_rep_one__8f883818cedd
-- name    : P2M_Formalism_IndefR_Eqv_KerDiag_rep_one__8f883818cedd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:17.536281+00:00
-- url     : https://prove2.me/theorems/daa38109-514d-57ad-a202-f2a99fa07c9e
-- title:
--   P2 M Formalism Indef R Eqv Ker Diag rep one  8f883818cedd: P2 M Formalism Indef R Eqv Ker Diag rep one  8f883818cedd
-- statement:
--   The P2 M Formalism Indef R Eqv Ker Diag rep one  8f883818cedd construction uses the P2 M Formalism Indef R Eqv Ker Diag rep one  8f883818cedd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/DensLow.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/DensLow.lean#L40-L43

import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Definitions.hex_27.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_DensLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)

theorem P2M_Formalism_IndefR_Eqv_KerDiag_rep_one__8f883818cedd : M.rep τ 1 = 1 := by sorry

alias «Formalism».«IndefR».«Eqv».«KerDiag».«rep_one'» := P2M_Formalism_IndefR_Eqv_KerDiag_rep_one__8f883818cedd
