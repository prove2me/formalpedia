-- Prove2me | Theorems.hex_cc.hex_78.Thm_Formalism_MainNotions_BridgeLemma_d_minor_eq
-- name    : Formalism.MainNotions.BridgeLemma.d_minor_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:54:28.102924+00:00
-- url     : https://prove2.me/theorems/cc789824-8bd6-5f7f-8bc3-aac251c4855a
-- title:
--   Bridge Lemma: d minor eq
-- statement:
--   The Bridge Lemma construction uses the d minor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfEquivalentStatement.lean#L584-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfEquivalentStatement.lean#L584-L599

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Matrix
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)

theorem Formalism.MainNotions.BridgeLemma.d_minor_eq (t : D.s.Term u u') (τ : D.what₂.Tau) (l : ℕ) (h : l ≤ D.R.rS + 1) :
    ((Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (Y.W τ).z (Y.W τ).z' (Y.γ t τ)).submatrix (Fin.castLE h) (Fin.castLE h)).det =
      (((∏ a : Fin l, rhoF D (Fin.castLE h a)) ^ 2 : ℝ) : ℂ) *
        embS D τ ((ZhatL (X.fl t) (X.fl' t)).submatrix (Fin.castLE h) (Fin.castLE h)).det := by sorry
